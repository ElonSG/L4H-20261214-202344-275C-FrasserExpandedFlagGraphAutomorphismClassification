import Mathlib

universe u w

/-- Finite symmetric two-design with index one, point and block count `v`,
and block size and replication number `k`. -/
def frasserSymmetricDesign {P : Type u} {B : Type w}
    (I : P → B → Prop) (v k : ℕ) : Prop :=
  k < v ∧ Nonempty (P ≃ Fin v) ∧ Nonempty (B ≃ Fin v) ∧
    (∀ b, Nonempty (Fin k ≃ {p : P // I p b})) ∧
    (∀ p, Nonempty (Fin k ≃ {b : B // I p b})) ∧
    (∀ p q, p ≠ q → ∃! b, I p b ∧ I q b)

def FrasserFlag {P : Type u} {B : Type w} (I : P → B → Prop) :=
  {x : P × B // I x.1 x.2}

abbrev FrasserVertex {P : Type u} {B : Type w} (I : P → B → Prop) (K : ℕ) :=
  (P × Fin K) ⊕ FrasserFlag I

private def frasserAdj {P : Type u} {B : Type w} {I : P → B → Prop} {K : ℕ} :
    FrasserVertex I K → FrasserVertex I K → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x ≠ y
  | .inl x, .inr f => x.1 = f.val.1
  | .inr f, .inl x => x.1 = f.val.1
  | .inr f, .inr g => f.val.2 = g.val.2 ∧ f ≠ g

/-- The expanded flag graph in Definition 3.1 of arXiv:2612.17499v1. -/
def frasserGraph {P : Type u} {B : Type w} (I : P → B → Prop) (K : ℕ) :
    SimpleGraph (FrasserVertex I K) where
  Adj := frasserAdj
  symm := ⟨by
    rintro (x | f) (y | g) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (x | f) h <;> exact h.2 rfl⟩

structure FrasserDesignAut {P : Type u} {B : Type w} (I : P → B → Prop) where
  point : Equiv.Perm P
  block : Equiv.Perm B
  preserves : ∀ p b, I (point p) (block b) ↔ I p b

structure FrasserAutData {P : Type u} {B : Type w} (I : P → B → Prop) (K : ℕ) where
  incidence : FrasserDesignAut I
  coordinate : P → Equiv.Perm (Fin K)

/-- Apply `second` first. Coordinate permutations are indexed by source points. -/
def frasserComp {P : Type u} {B : Type w} {I : P → B → Prop} {K : ℕ}
    (first second : FrasserAutData I K) : FrasserAutData I K where
  incidence :=
    ⟨second.incidence.point.trans first.incidence.point,
      second.incidence.block.trans first.incidence.block,
      fun p b => (first.incidence.preserves _ _).trans (second.incidence.preserves p b)⟩
  coordinate p := (second.coordinate p).trans (first.coordinate (second.incidence.point p))

private def frasserPointPerm {P : Type u} {B : Type w} {I : P → B → Prop} {K : ℕ}
    (d : FrasserAutData I K) : Equiv.Perm (P × Fin K) :=
  (Equiv.sigmaEquivProd P (Fin K)).symm.trans
    ((Equiv.sigmaCongr d.incidence.point d.coordinate).trans (Equiv.sigmaEquivProd P (Fin K)))

private def frasserFlagPerm {P : Type u} {B : Type w} {I : P → B → Prop}
    (s : FrasserDesignAut I) : Equiv.Perm (FrasserFlag I) :=
  (s.point.prodCongr s.block).subtypeEquiv preservesPair
where
  preservesPair (x : P × B) :
      I x.1 x.2 ↔ I ((s.point.prodCongr s.block) x).1 ((s.point.prodCongr s.block) x).2 :=
    (s.preserves x.1 x.2).symm

def frasserLift {P : Type u} {B : Type w} {I : P → B → Prop} {K : ℕ}
    (d : FrasserAutData I K) : frasserGraph I K ≃g frasserGraph I K where
  toEquiv := (frasserPointPerm d).sumCongr (frasserFlagPerm d.incidence)
  map_rel_iff' := by
    rintro (x | f) (y | g)
    · change (d.incidence.point x.1 = d.incidence.point y.1 ∧
          frasserPointPerm d x ≠ frasserPointPerm d y) ↔ x.1 = y.1 ∧ x ≠ y
      exact and_congr d.incidence.point.injective.eq_iff
        (not_congr (frasserPointPerm d).injective.eq_iff)
    · exact d.incidence.point.injective.eq_iff
    · exact d.incidence.point.injective.eq_iff
    · change (d.incidence.block f.val.2 = d.incidence.block g.val.2 ∧
          frasserFlagPerm d.incidence f ≠ frasserFlagPerm d.incidence g) ↔
          f.val.2 = g.val.2 ∧ f ≠ g
      exact and_congr d.incidence.block.injective.eq_iff
        (not_congr (frasserFlagPerm d.incidence).injective.eq_iff)

/-- Frasser's Problem 3, arXiv:2612.17499v1, §6.5, printed page 21. -/
def wishpool_target_prop : Prop :=
  ∀ (P : Type u) (B : Type w) (v k K : ℕ) (I : P → B → Prop),
    3 ≤ k → 1 ≤ K → frasserSymmetricDesign I v k →
      (∀ a : frasserGraph I K ≃g frasserGraph I K,
        ∃! d : FrasserAutData I K, frasserLift d = a) ∧
      (∀ first second : FrasserAutData I K,
        frasserLift (frasserComp first second) =
          (frasserLift first).comp (frasserLift second))
