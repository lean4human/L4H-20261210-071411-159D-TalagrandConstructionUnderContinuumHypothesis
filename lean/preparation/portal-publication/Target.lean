import Mathlib

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Ordinal Cardinal ENNReal Topology

abbrev TalagrandCoord (a : Ordinal.{0}) := Set.Iio a
abbrev TalagrandCube (a : Ordinal.{0}) := TalagrandCoord a → Bool
abbrev TalagrandLabel := TalagrandCoord (ω₁ : Ordinal.{0})
abbrev TalagrandStage := {a : TalagrandLabel // (ω : Ordinal.{0}) ≤ a.1}

def TalagrandStage.next (a : TalagrandStage) : TalagrandLabel :=
  ⟨Order.succ a.1.1, (Cardinal.isSuccLimit_omega 1).succ_lt a.1.2⟩

def talagrandRestrict {b a : Ordinal.{0}} (h : b ≤ a)
    (x : TalagrandCube a) : TalagrandCube b :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 h⟩

structure TalagrandSystem where
  carrier : (a : TalagrandLabel) → Set (TalagrandCube a.1)
  closed : ∀ a, IsClosed (carrier a)
  nonempty : ∀ a, (carrier a).Nonempty
  compatible : ∀ (a b : TalagrandLabel) (h : a ≤ b) (x : carrier b),
    talagrandRestrict h x.1 ∈ carrier a
  onto : ∀ (a b : TalagrandLabel) (h : a ≤ b) (y : carrier a),
    ∃ x : carrier b, talagrandRestrict h x.1 = y.1

abbrev TalagrandSystem.Space (H : TalagrandSystem) (a : TalagrandLabel) := H.carrier a

def TalagrandSystem.map (H : TalagrandSystem) (a b : TalagrandLabel) (h : a ≤ b) :
    C(H.Space b, H.Space a) where
  toFun x := ⟨talagrandRestrict h x.1, H.compatible a b h x⟩
  continuous_toFun := ((Pi.continuous_precomp' _).comp continuous_subtype_val).subtype_mk _

def TalagrandSystem.threads (H : TalagrandSystem) (l : Ordinal.{0}) (hl : l ≤ ω₁) :
    Set (TalagrandCube l) :=
  {x | ∀ a : TalagrandCoord l,
    talagrandRestrict (le_of_lt a.2) x ∈ H.carrier ⟨a.1, a.2.trans_le hl⟩}

abbrev TalagrandSystem.Limit (H : TalagrandSystem) := H.threads ω₁ le_rfl

noncomputable def TalagrandSystem.projection (H : TalagrandSystem) (a : TalagrandLabel) :
    C(H.Limit, H.Space a) where
  toFun x := ⟨talagrandRestrict (le_of_lt a.2) x.1, x.2 a⟩
  continuous_toFun := ((Pi.continuous_precomp' _).comp continuous_subtype_val).subtype_mk _

instance (H : TalagrandSystem) (a : TalagrandLabel) : MeasurableSpace (H.Space a) :=
  borel (H.Space a)

instance (H : TalagrandSystem) : MeasurableSpace H.Limit := borel H.Limit

instance (H : TalagrandSystem) : CompactSpace H.Limit := by
  have h : IsClosed H.Limit := by
    unfold TalagrandSystem.Limit TalagrandSystem.threads
    simp only [ofPred_forall]
    exact isClosed_iInter fun a => (H.closed _).preimage (Pi.continuous_precomp' _)
  exact h.isClosedEmbedding_subtypeVal.compactSpace

def talagrandSplit {X : Type*} (Y Z : Set X) : Set (X × Bool) :=
  {p | (p.1 ∈ Y ∧ p.2 = false) ∨ (p.1 ∈ Z ∧ p.2 = true)}

def TalagrandSystem.Geometry (H : TalagrandSystem) : Prop :=
  (∀ a : TalagrandLabel, a.1 ≤ ω → H.carrier a = univ) ∧
  (∀ a : TalagrandStage, ∃ Y Z : Set (H.Space a.1),
    IsClosed Y ∧ IsClosed Z ∧ Y ∪ Z = univ ∧
      H.carrier a.next = Set.range (fun z : talagrandSplit Y Z =>
        fun i : TalagrandCoord (Order.succ a.1.1) =>
          if hi : i.1 < a.1.1 then z.1.1.1 ⟨i.1, hi⟩ else z.1.2)) ∧
  (∀ l : TalagrandLabel, ω < l.1 → Order.IsSuccLimit l.1 →
    H.carrier l = H.threads l.1 l.2.le) ∧
  (∀ a : TalagrandLabel, Surjective (H.projection a)) ∧
  (∀ a : TalagrandLabel, CompactSpace (H.Space a) ∧ T2Space (H.Space a) ∧
    ZeroDimensionalSpace (H.Space a) ∧ MetrizableSpace (H.Space a)) ∧
  Nonempty H.Limit ∧ T2Space H.Limit ∧ ZeroDimensionalSpace H.Limit

structure TalagrandSupport (X : Type*) [TopologicalSpace X] where
  clopen : ℕ → Clopens X
  nonempty : ∀ n, (clopen n : Set X).Nonempty
  disjoint : Pairwise fun m n => Disjoint (clopen m : Set X) (clopen n : Set X)

def TalagrandRegularSigned (X : Type*) [TopologicalSpace X] [MeasurableSpace X] :=
  {s : SignedMeasure X // Measure.Regular s.toJordanDecomposition.posPart ∧
    Measure.Regular s.toJordanDecomposition.negPart}

def TalagrandBirth {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (V : TalagrandSupport X) :=
  {s : ℕ → TalagrandRegularSigned X // ∀ n,
    (s n).1.totalVariation univ = 1 ∧
    (s n).1.totalVariation (V.clopen n : Set X)ᶜ = 0 ∧
    (1 / 2 : ℝ≥0∞) ≤ (s n).1.toJordanDecomposition.posPart univ}

structure TalagrandData (H : TalagrandSystem) where
  U : (r : TalagrandStage) → TalagrandLabel → TalagrandSupport (H.Space r.1)
  B : (r : TalagrandStage) → ℕ → Clopens (H.Space r.1)
  V : (r : TalagrandStage) → TalagrandSupport (H.Space r.1)
  nu : (r : TalagrandStage) → TalagrandLabel → TalagrandBirth (V r)
  row : TalagrandStage → TalagrandStage
  label : TalagrandStage → TalagrandLabel
  I : TalagrandStage → TalagrandLabel → Set ℕ
  J : TalagrandStage → TalagrandLabel → TalagrandLabel → Set ℕ
  N : TalagrandStage → TalagrandLabel → Bool → Set ℕ

abbrev talagrandAlong (J : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 J

def TalagrandData.Lift {H : TalagrandSystem} (D : TalagrandData H)
    (r : TalagrandStage) (d a : TalagrandLabel) (h : r.1 ≤ a) (n : ℕ)
    (s : SignedMeasure (H.Space a)) : Prop :=
  s.totalVariation univ = 1 ∧ s.map (H.map r.1 a h) = ((D.nu r d).1 n).1

structure TalagrandData.Laws {H : TalagrandSystem} (D : TalagrandData H) : Prop where
  exhaustive : ∀ r, Surjective (D.U r) ∧ Surjective (D.B r) ∧ Surjective (D.nu r)
  cofinal : ∀ (r : TalagrandStage) (d base : TalagrandLabel),
    ∃ a : TalagrandStage, base < a.1 ∧ r < a ∧ D.row a = r ∧ D.label a = d
  A : ∀ (r : TalagrandStage) (d a : TalagrandLabel), r.1 < a → d < a → D.J r d a ⊆ D.I r a
  B : ∀ (r : TalagrandStage) (d : TalagrandLabel), Disjoint (D.N r d false) (D.N r d true)
  C : ∀ (r : TalagrandStage) (d a : TalagrandLabel) (e : Bool), r.1 < a → d < a → (D.J r d a ∩ D.N r d e).Infinite
  DI : ∀ (r : TalagrandStage) (a b : TalagrandLabel), r.1 < a → a ≤ b → D.I r b ≤ᶠ[cofinite] D.I r a
  DJ : ∀ (r : TalagrandStage) (d a b : TalagrandLabel), r.1 < a → d < a → a ≤ b → D.J r d b ≤ᶠ[cofinite] D.J r d a
  E : ∀ (r : TalagrandStage) (a : TalagrandLabel) (h : r.1 < a) (i : TalagrandCoord a.1), r.1.1 ≤ i.1 →
    ∀ᶠ n in talagrandAlong (D.I r a), ∀ x y : H.Space a,
      H.map r.1 a h.le x ∈ (D.V r).clopen n →
      H.map r.1 a h.le y ∈ (D.V r).clopen n →
      H.map r.1 a h.le x = H.map r.1 a h.le y → x.1 i = y.1 i
  F : ∀ (r : TalagrandStage) (d a : TalagrandLabel) (hr : r.1 < a), d < a →
    ∀ s : ℕ → TalagrandRegularSigned (H.Space a),
    (∀ n, D.Lift r d a hr.le n (s n).1) →
    ∃ μ : TalagrandRegularSigned (H.Space a), μ.1.totalVariation.real univ ≤ 1 ∧
      ∀ f : C(H.Space a, ℝ),
        Tendsto (fun n => ∫ᵛ x, f x ∂•((s n).1)) (talagrandAlong (D.J r d a))
          (𝓝 (∫ᵛ x, f x ∂•(μ.1)))
  G : ∀ a, ∃ hr : D.row a ≤ a, D.label a ≤ a.1 ∧
    (∀ n, ((D.V a).clopen n : Set (H.Space a.1)) =
      H.map (D.row a).1 a.1 hr ⁻¹' ((D.U (D.row a) (D.label a)).clopen n : Set _)) ∧
    ∀ s : ℕ → SignedMeasure (H.Space a.next),
      (∀ n, D.Lift (D.row a) (D.label a) a.next
        ((show (D.row a).1 ≤ a.1 from hr).trans
          (show a.1 ≤ a.next from Order.le_succ a.1.1)) n (s n)) →
      let Z : Set (H.Space a.next) := {x | x.1 ⟨a.1.1, Order.lt_succ a.1.1⟩ = true}
      {n | (1 / 6 : ℝ) ≤ s n Z}.Infinite ∧ {n | s n Z = 0}.Infinite

def TalagrandSystem.Conclusions (H : TalagrandSystem) : Prop :=
  let K := H.Limit
  (∀ A B : Set K, IsClosed A → IsClosed B → Disjoint A B →
    (A ≃ₜ B) → ¬ MetrizableSpace A → ¬ MetrizableSpace B → False) ∧
  (∀ T : ℕ → Set K, (∀ n, IsCompact (T n)) → (∀ n, (T n).Nonempty) →
    (∀ n, ∃ A B : Set K, A ⊆ T n ∧ B ⊆ T n ∧ Disjoint A B ∧
      Nonempty (T (n + 1) ≃ₜ A) ∧ Nonempty (T (n + 1) ≃ₜ B)) → False) ∧
  (∀ h : StoneCech ℕ → WeakDual ℝ C(K, ℝ), Continuous h →
    (∀ p, ‖WeakDual.toStrongDual (h p)‖ ≤ 1) → ¬ Injective h) ∧
  (∀ (F : ℕ → StrongDual ℝ C(K, ℝ)) (FInf : StrongDual ℝ C(K, ℝ)),
    (∀ g, Tendsto (fun n => F n g) atTop (𝓝 (FInf g))) →
    ∀ Φ : StrongDual ℝ (StrongDual ℝ C(K, ℝ)),
      Tendsto (fun n => Φ (F n)) atTop (𝓝 (Φ FInf))) ∧
  (∀ (x : ℕ → K) (p : K), Tendsto x atTop (𝓝 p) → ∀ᶠ n in atTop, x n = p) ∧
  (∀ f : StoneCech ℕ → K, Continuous f → ¬ Injective f)

def wishpool_target_prop : Prop :=
  Cardinal.continuum.{0} = ℵ₁ →
    ∃ (H : TalagrandSystem) (D : TalagrandData H), H.Geometry ∧ D.Laws ∧ H.Conclusions
