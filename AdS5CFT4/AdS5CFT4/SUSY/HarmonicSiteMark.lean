import AdS5CFT4.SUSY.HarmonicSiteGrades
import AdS5CFT4.SUSY.HarmonicMarkedCompression
import AdS5CFT4.SUSY.FullMixedAngularMarkParity
import Mathlib.Logic.Equiv.Set
/-! Canonical finite marked alphabet exhausting every legal
site occupation up to the total oscillator budget D. The
even and odd letter cardinalities come from actual exterior
occupation parity, rather than a manually selected species list. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed HarmonicPair
open scoped Classical BigOperators

abbrev LegalSite (D:ℕ):={u:{u:SiteOcc // siteDegree u≤D} // siteWeight u.val=2}
def evenSite (D:ℕ):Set (LegalSite D):={u|(-1:ℂ)^siteFermions u.val.val=1}
local instance (D:ℕ):Fintype (LegalSite D):=Fintype.ofFinite _
local instance (D:ℕ):Fintype (evenSite D):=Fintype.ofFinite _
local instance (D:ℕ):Fintype ((evenSite D)ᶜ:Set (LegalSite D)):=Fintype.ofFinite _

def evenCount (D:ℕ):ℕ:=Fintype.card (evenSite D)
def oddCount (D:ℕ):ℕ:=Fintype.card ((evenSite D)ᶜ:Set (LegalSite D))
def labelSite (D:ℕ):Label (evenCount D) (oddCount D)≃LegalSite D :=
  (Equiv.sumCongr (Fintype.equivFin (evenSite D)).symm
    (Fintype.equivFin ((evenSite D)ᶜ:Set (LegalSite D))).symm).trans (Equiv.Set.sumCompl (evenSite D))

def siteLabelRead (D:ℕ) (u:Label (evenCount D) (oddCount D)):SiteOcc:=(labelSite D u).val.val
lemma actual_site_label_injective (D:ℕ):Function.Injective (siteLabelRead D):=
  Subtype.val_injective.comp (Subtype.val_injective.comp (labelSite D).injective)

theorem site_label_weight (D:ℕ) (u:Label (evenCount D) (oddCount D)):
    siteWeight (siteLabelRead D u)=2 := (labelSite D u).property
theorem site_label_degree (D:ℕ) (u:Label (evenCount D) (oddCount D)):
    siteDegree (siteLabelRead D u)≤D := (labelSite D u).val.property

theorem site_label_parity (D:ℕ) (u:Label (evenCount D) (oddCount D)):
    (-1:ℂ)^siteFermions (siteLabelRead D u)=paritySign (odd u) := by
  cases u with
  | inl x =>
    exact ((Fintype.equivFin (evenSite D)).symm x).property
  | inr x =>
    have J:=((Fintype.equivFin ((evenSite D)ᶜ:Set (LegalSite D))).symm x).property
    change ¬((-1:ℂ)^siteFermions (siteLabelRead D (.inr x))=1) at J
    change (-1:ℂ)^siteFermions (siteLabelRead D (.inr x))=-1
    exact (neg_one_pow_eq_or ℂ _).resolve_left J

def rawSiteMark (D:ℕ):Mark (evenCount D) (oddCount D) where
  read u:=pairRead (siteLabelRead D u.1) (siteLabelRead D u.2)
  injective:=by
    intro u v E
    apply Prod.ext
    · apply actual_site_label_injective D
      simpa using congrArg (siteRead false) E
    · apply actual_site_label_injective D
      simpa using congrArg (siteRead true) E
  scale _:=1
  nonzero _:=one_ne_zero
  physical u:=by
    simp only [site_weight_read,read_left,read_right,site_label_weight,and_self]

def siteMark (D:ℕ):Mark (evenCount D) (oddCount D):=normalize (rawSiteMark D)
theorem site_mark_orthonormal (D:ℕ):orthonormal (siteMark D):=normalized_orthonormal _
theorem site_mark_legal (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    (-1:ℂ)^((siteMark D).read u).2.card=paritySign (pairParity u) := by
  change (-1:ℂ)^(pairRead (siteLabelRead D u.1) (siteLabelRead D u.2)).2.card=_
  rw [pair_fermion_count,read_left,read_right,pow_add,site_label_parity,site_label_parity]
  unfold pairParity
  cases odd u.1 <;> cases odd u.2 <;> norm_num [paritySign]

theorem complete_legal_pair (D:ℕ) (o:Occ)
    (P:weightExp false o=2∧weightExp true o=2) (H:degree o≤D):
    ∃u:LPair (evenCount D) (oddCount D),(siteMark D).read u=o := by
  have E:=pair_degree_read o
  let l:LegalSite D:=⟨⟨siteRead false o,by omega⟩,by rw [←site_weight_read];exact P.1⟩
  let r:LegalSite D:=⟨⟨siteRead true o,by omega⟩,by rw [←site_weight_read];exact P.2⟩
  refine ⟨((labelSite D).symm l,(labelSite D).symm r),?_⟩
  change pairRead (siteLabelRead D ((labelSite D).symm l)) (siteLabelRead D ((labelSite D).symm r))=o
  simp [siteLabelRead,l,r]

#print axioms site_mark_orthonormal
#print axioms site_mark_legal
#print axioms complete_legal_pair
end AdS5CFT4.SUSY.MarkedAngular
