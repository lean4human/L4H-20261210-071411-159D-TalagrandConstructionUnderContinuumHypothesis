-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Topology.InverseLimit.TalagrandTopologicalConsequences

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Ordinal Cardinal ENNReal Topology
open D5.S3.Topology.InverseLimit
open SignedProperLimit SignedBirthEnumeration SignedOrdinalHistoryState

private abbrev coordinateAfter {b : Ordinal.{0}} (x : TalagrandLabel) (hx : x.1 ≤ b) :
    Coord (Order.succ b) :=
  ⟨x.1, hx.trans_lt (Order.lt_succ b)⟩

private theorem cutoffAfter {b : Ordinal.{0}} (h : b < ω₁) : Order.succ b < ω₁ :=
  (Cardinal.isSuccLimit_omega 1).succ_lt h

private def supportView {X : Type*} [TopologicalSpace X] (V : SupportFamily X) :
    TalagrandSupport X :=
  ⟨V.clopen, V.nonempty, V.disjoint⟩

private noncomputable def talagrandSystem (hCH : Cardinal.continuum.{0} = ℵ₁) :
    TalagrandSystem :=
  let H := SignedOrdinalRealization.finalPrefix hCH
  ⟨H.carrier, H.closed, H.nonempty, H.compatible, H.onto⟩

private noncomputable def talagrandData (hCH : Cardinal.continuum.{0} = ℵ₁) :
    TalagrandData (talagrandSystem hCH) where
  U r d := supportView ((SignedOrdinalActualReindex.actualBirth hCH r).U d)
  B r := (SignedOrdinalActualReindex.actualBirth hCH r).B
  V r := supportView ((SignedOrdinalActualReindex.actualBirth hCH r).V)
  nu r := (SignedOrdinalActualReindex.actualBirth hCH r).nu
  row := SignedOrdinalActualReindex.eventRow hCH
  label := SignedOrdinalActualReindex.eta hCH
  I r a :=
    let h := cutoffAfter (max_lt r.1.2 a.2)
    (SignedOrdinalReindexedLaws.properData hCH h).I
      (coordinateAfter r.1 (le_max_left _ _)) (coordinateAfter a (le_max_right _ _))
  J r d a :=
    let h := cutoffAfter (max_lt (max_lt r.1.2 d.2) a.2)
    (SignedOrdinalReindexedLaws.properData hCH h).J
      (coordinateAfter r.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (coordinateAfter d ((le_max_right _ _).trans (le_max_left _ _)))
      (coordinateAfter a (le_max_right _ _))
  N r d e :=
    let h := cutoffAfter (max_lt r.1.2 d.2)
    (SignedOrdinalReindexedLaws.properData hCH h).N
      (coordinateAfter r.1 (le_max_left _ _)) (coordinateAfter d (le_max_right _ _)) e

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro hCH
  obtain ⟨⟨_, hinit, hlimit, henums, hslices, hstep, hcofinal⟩, hstages, hsplit,
    hcylinder, hproperLimit, _, _, _, hcopies, hno2dcp, hball, hgroth, hseq, hpoint, _⟩ :=
    TalagrandTopologicalConsequences.actual_CH_Talagrand_scheme_and_endpoints hCH
  refine ⟨talagrandSystem hCH, talagrandData hCH, ?_, ?_, ?_⟩
  · exact ⟨hinit.1, hsplit, hproperLimit, hlimit.2.2.2.2.2.2, hstages,
      hlimit.2.1, hlimit.2.2.2.1, hlimit.2.2.2.2.1⟩
  · have laws (b : TalagrandLabel) :=
      (hslices (Order.succ b.1) (cutoffAfter b.2)).2.1
    refine
      { exhaustive := ?_
        cofinal := hcofinal
        A := ?_
        B := ?_
        C := ?_
        DI := ?_
        DJ := ?_
        E := ?_
        F := ?_
        G := ?_ }
    · intro r
      obtain ⟨hU, hB, hnu, _⟩ := henums r
      refine ⟨?_, hB, hnu⟩
      intro V
      obtain ⟨d, hd⟩ := hU ⟨V.clopen, V.nonempty, V.disjoint⟩
      exact ⟨d, congrArg supportView hd⟩
    · intro r d a hra hda
      exact (laws a).A (coordinateAfter r.1 hra.le) (coordinateAfter d hda.le)
        (coordinateAfter a le_rfl) r.2 hra hda
    · intro r d
      let h := cutoffAfter (max_lt r.1.2 d.2)
      exact ((hslices _ h).2.1).B (coordinateAfter r.1 (le_max_left _ _))
        (coordinateAfter d (le_max_right _ _)) r.2
    · intro r d a e hra hda
      exact (laws a).C (coordinateAfter r.1 hra.le) (coordinateAfter d hda.le)
        (coordinateAfter a le_rfl) e r.2 hra hda
    · intro r a b hra hab
      exact (laws b).DI (coordinateAfter r.1 (hra.le.trans hab))
        (coordinateAfter a hab) (coordinateAfter b le_rfl) r.2 hra hab
    · intro r d a b hra hda hab
      exact (laws b).DJ (coordinateAfter r.1 (hra.le.trans hab))
        (coordinateAfter d (hda.le.trans hab)) (coordinateAfter a hab)
        (coordinateAfter b le_rfl) r.2 hra hda hab
    · intro r a hra i hi
      let h := cutoffAfter a.2
      let rc := coordinateAfter r.1 hra.le
      have hE := (laws a).E rc (coordinateAfter a le_rfl) hra i r.2 hi
      have hv (n : ℕ) :
          (SignedOrdinalReindexedLaws.properData hCH h).V rc n =
            ((talagrandData hCH).V r).clopen n := by
        change (if hrow : ω ≤ r.1.1 then _ else ∅) = _
        rw [dif_pos r.2]
        rfl
      filter_upwards [hE] with n hn
      rw [hv n] at hn
      exact hn
    · intro r d a hra hda s hs
      let h := cutoffAfter a.2
      let rc := coordinateAfter r.1 hra.le
      let dc := coordinateAfter d hda.le
      let ac := coordinateAfter a le_rfl
      have hs' : ∀ n, (SignedOrdinalRealization.properSlice hCH h).OldClass
          (SignedOrdinalReindexedLaws.properData hCH h) rc dc ac hra.le n (s n) := by
        intro n
        refine ⟨(hs n).1, (hs n).2.trans ?_⟩
        exact ((hslices _ h).2.2 rc r.2 d n).symm
      obtain ⟨μ, hμmass, hμ⟩ := (laws a).F rc dc ac hra r.2 hda s hs'
      refine ⟨μ, hμmass, ?_⟩
      intro f
      exact ((WeakDual.eval_continuous f).tendsto _).comp hμ
    · intro a
      obtain ⟨hra, hlabel, hlaunch, _, hG⟩ := hstep a
      refine ⟨hra, hlabel, hlaunch, ?_⟩
      intro s hs
      have h := (hG s (fun n => (hs n).2) (fun n => (hs n).1)).2
      rw [hcylinder a] at h
      exact h
  · refine ⟨?_, hno2dcp, hball, hgroth, hseq, hpoint⟩
    intro A B hA _ hdisjoint e hnonmetric _
    letI : Finite A := (hcopies A B hA e hdisjoint).1.to_subtype
    letI : DiscreteTopology A := inferInstance
    exact hnonmetric inferInstance
