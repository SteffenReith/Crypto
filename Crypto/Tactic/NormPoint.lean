import Mathlib
import Crypto.Curves.PointMult
import Crypto.Curves.Decidable
import Crypto.Curves.P29

open WeierstrassCurve Affine Point
open Lean Meta Elab Tactic

-- Certificate chain for scalar multiplication:
-- the structure mirrors the double-and-add chain for a given scalar. -/
inductive AddChain
  | one     : AddChain
  | dbl     : AddChain → AddChain  -- smult (2*k) P = 2 * smult k P
  | dbl_add : AddChain → AddChain  -- smult (2*k+1) P = 2 * smult k P + P
deriving Repr

-- Build an addition chain type for a given Nat. This is a linked list
-- of double / double and add steps to reach n.
--
-- Remark: Here we can use a better heuristics to find a shorter chain
-- The problem of addition-chains is NP-hard, hence for small n an
-- exhaustive search or a better heuristics can find a shorter
-- chain.
private def buildChain : ℕ → AddChain
  | 0 | 1 => .one
  | m + 2  =>
    (if (m + 2) % 2 == 0 then AddChain.dbl else AddChain.dbl_add) (buildChain ((m + 2) / 2))
  termination_by n => n
  decreasing_by all_goals exact Nat.div_lt_self' (m + 1) 0

-- Construct a complete reduced expression. In our case h is a proof
-- for the form "n * P = double_and_add_chain". rhs is "double_and_add_chain = Point"
-- Finally Eq.trans h double_and_add_chain gives an expression for
-- "n * P = Point". So "mid" is the double_and_add_chain and mMid
-- gives a proof term for "mid = rhs"
-- Finally we build "n * P = Point" be using "Eq.trans"
private def transDecide (h : Expr) (rhs : Expr) : MetaM Expr := do
  let hType ← inferType h -- Get the type of h
  let .some (pointTy, _, mid) := hType.eq? -- Decompose the equation
    | throwError "norm_point: expected an equality, got {hType}"
  let hMid ← mkDecideProof (mkApp3 (.const ``Eq [.succ .zero]) pointTy mid rhs)
  mkAppM ``Eq.trans #[h, hMid]

-- Walk a given addition chain and build a proof term of
-- type `smult m P = <concrete point>` step by step.
-- Do a match for all three possible constructors of
-- AdditionChain
private def buildProof (P : Expr) : AddChain → MetaM Expr
  | .one       => mkAppM ``smult_one #[P]
  | .dbl c     => do mkAppM ``smult_even_step' #[P, ← buildProof P c]
  | .dbl_add c => do mkAppM ``smult_odd_step'  #[P, ← buildProof P c]

-- Tactic for goals of the form "smult n P = Q" where n, P, and Q
-- are ground (concrete) terms. First get the goal, then check
-- whether it has the needed form "smult n P = Q"
elab "norm_point" : tactic => do
  let goal ← getMainGoal
  let .some (_, lhs, rhs) := (← inferType (.mvar goal)).eq?
    | throwError "norm_point: expected an equality goal"
  if !lhs.isAppOf ``smult then
    throwError "norm_point: LHS is not an smult application"
  let .app smultN P ← whnfR lhs
    | throwError "norm_point: cannot decompose smult"
  let .app _      n ← whnfR smultN
    | throwError "norm_point: cannot decompose smult n"
  let .lit (.natVal m) ← whnf n
    | throwError "norm_point: scalar is not a literal"
  let proof ←
    if m == 0 then transDecide (← mkAppM ``smult_zero #[P]) rhs
    else transDecide (← buildProof P (buildChain m)) rhs
  goal.assign proof

-- ────────────────────────────────────────────────────────────────
-- Test
-- ────────────────────────────────────────────────────────────────

section NormPoint_Test
open NIST

private abbrev G₂₉ : hankerson.curve.Point :=
  Point.some hankerson.basePoint.1 hankerson.basePoint.2 hankerson.isNonSingular

private example : smult 37 G₂₉ = 0 := by norm_point

end NormPoint_Test
