import LoVe.LoVelib
open LoVe

#print State

inductive Stmt : Type where
  | skip : Stmt
  | assign : String → (State → ℕ) → Stmt
  | seq : Stmt → Stmt → Stmt
  | ifThenElse : (State → Bool) → Stmt → Stmt → Stmt
  | whileDo: (State → Bool) → Stmt → Stmt

infixr:90 "; " => Stmt.seq

def sillyLoop : Stmt :=
  Stmt.whileDo (fun s ↦ s "x" > s "y")
    (Stmt.skip ;
    Stmt.assign "x" (fun s ↦ s "x" - 1))

-- 大步语义
inductive BigStep : Stmt × State → State → Prop where
  | skip (s) : BigStep (Stmt.skip, s) s
  | assign (x a s) : BigStep (Stmt.assign x a, s) (s[x ↦ a s])
  | seq (S T s t u) (hS: BigStep (S, s) t) (hT: BigStep (T, t) u)
    : BigStep (Stmt.seq S T, s) u
  | if_true (B S T s t) (hcond : B s) (hbody : BigStep (S, s) t)
    : BigStep (Stmt.ifThenElse B S T, s) t
  | if_false (B S T s t) (hcond : ¬ B s) (hbody : BigStep (T, s) t)
    : BigStep (Stmt.ifThenElse B S T, s) t
  | while_true (B S s t u) (hcond : B s) (hbody : BigStep (S, s) t)
    (hrest : BigStep (Stmt.whileDo B S, t) u)
    : BigStep (Stmt.whileDo B S, s) u
  | while_false (B S s) (hcond : ¬ B s) : BigStep (Stmt.whileDo B S, s) s

infix:110 " ⟹ " => BigStep

partial def eval : Stmt → State → State
  | Stmt.skip, s => s
  | Stmt.assign x a, s => s[x ↦ a s]
  | S; T, s => (eval T (eval S s))
  | Stmt.ifThenElse b S T, s => if b s then eval S s else eval T s
  | Stmt.whileDo b S, s => if b s then eval (Stmt.whileDo b S) (eval S s) else s

theorem sillyLoop_from_1_BigStep :
  -- in the State everything is 0 at first
  (sillyLoop, (fun _ ↦ 0)["x" ↦ 1]) ⟹ (fun _ ↦ 0)
  :=
by
  rw [sillyLoop]
  apply BigStep.while_true
  · simp
  · apply BigStep.seq
    · apply BigStep.skip
    · apply BigStep.assign
  · simp
    apply BigStep.while_false
    simp

theorem BigStep_deterministic {Ss l r} (hl : Ss ⟹ l) (hr : Ss ⟹ r) :
  l = r :=
by
  induction hl generalizing r with
  | skip s => cases hr with
    | skip _ => simp
  | assign x a s => cases hr with
    | assign _ _ _ => simp
  | seq S T s t u hS hT ihS ihT =>
    cases hr with
    | seq _ _ _ t' _ hS' hT' =>
      apply ihT
      rw [← ihS hS'] at hT'
      exact hT'
  | if_true B S T s t hcond hbody ihbody =>
    cases hr with
    | if_true _ _ _ _ _ hcond' hbody' => apply ihbody hbody'
    | if_false _ _ _ _ _ hcond' _ =>
      -- notice there are two ways to solve contradictions other than aesop:
      exfalso
      exact hcond' hcond
  | if_false B S T s t hcond hbody ihbody =>
    cases hr with
    | if_true _ _ _ _ _ hcond' hbody' =>
      exact False.elim (hcond hcond')
    | if_false _ _ _ _ _ hcond' hbody' => apply ihbody hbody'
  | while_true B S s t u hcond hbody hrest ihbody ihrest =>
    cases hr with
    | while_true _ _ _ t' _ _ hbody' hrest' =>
      apply ihbody at hbody'
      rw [← hbody'] at hrest'
      apply ihrest hrest'
    | while_false _ _ _ _ => aesop
  | while_false B S s t =>
    cases hr with
    | while_true _ _ _ _ _ _ => aesop
    | while_false _ _ _ _ => rfl

@[simp] theorem BigStep_skip_Iff {s t} :
  (Stmt.skip, s) ⟹ t ↔ t = s := by
  apply Iff.intro
  · intro h; apply BigStep_deterministic h (BigStep.skip s)
  · intro h; simp [h, BigStep.skip s]

@[simp] theorem BigStep_assign_Iff {x a s t} :
  (Stmt.assign x a, s) ⟹ t ↔ t = s[x ↦ a s] := by
  apply Iff.intro
  · intro h; apply BigStep_deterministic h (BigStep.assign x a s)
  · intro h; simp [h, BigStep.assign x a s]

@[simp] theorem BigStep_seq_Iff {S T s u} :
  (Stmt.seq S T, s) ⟹ u ↔ (∃t, (S, s) ⟹ t ∧ (T, t) ⟹ u) := by
  apply Iff.intro
  · intro h
    cases h with
    | seq _ _  _ t _ hS hT =>
    apply Exists.intro t
    simp [*]
  · intro h
    cases h with
    | intro t h =>
      apply BigStep.seq _ _ _ _ _ (And.left h) (And.right h)

@[simp] theorem BigStep_if_Iff {B S T s t} :
  (Stmt.ifThenElse B S T, s) ⟹ t ↔ (B s ∧ (S, s) ⟹ t) ∨ (¬ B s ∧ (T, s) ⟹ t)
  := by
  apply Iff.intro
  · intro h
    cases h with
    | if_true _ _ _ _ _ hcond hbody =>
      apply Or.inl
      exact And.intro hcond hbody
    | if_false _ _ _ _ _ hcond hbody =>
      apply Or.inr
      exact And.intro hcond hbody
  · intro h
    cases h with
    | inl h => apply BigStep.if_true _ _ _ _ _  (And.left h) (And.right h)
    | inr h => apply BigStep.if_false _ _ _ _ _  (And.left h) (And.right h)

@[simp] theorem BigStep_while_true_Iff {B S s u}  (hcond : B s) :
  (Stmt.whileDo B S, s) ⟹ u ↔ (∃t, (S, s) ⟹ t ∧ (Stmt.whileDo B S, t) ⟹ u)
  := by
  apply Iff.intro
  · intro h
    cases h with
    | while_false _ _ _ false => aesop
    | while_true _ _ _ t _ true hbody hrest =>
      exact Exists.intro t (And.intro hbody hrest)
  · intro h
    cases h with
    | intro t h =>
      exact BigStep.while_true _ _ _ _ _ hcond (And.left h) (And.right h)

@[simp] theorem BigStep_while_false_Iff {B S s u} (hcond : ¬ B s) :
  (Stmt.whileDo B S, s) ⟹ u ↔ (s = u)
  := by
  apply Iff.intro
  · intro h
    cases h with
    | while_false _ _ _ false => aesop
    | while_true _ _ _ t _ true hbody hrest => aesop
  · intro h
    rw [← h]
    apply BigStep.while_false
    exact hcond
