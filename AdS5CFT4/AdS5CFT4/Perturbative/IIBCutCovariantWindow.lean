import AdS5CFT4.Perturbative.IIBCutLorentzBoost
import AdS5CFT4.Perturbative.IIBCutCartesianWindow

/-! Translate the determinant-one longitudinal boost back to the very
same original Cartesian integration space; no alternative invariant
measure chosen by fiat. The covariant one-sided regulator window in the
two mass-squares is unchanged under the original boost.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Metric
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal

theorem flatSplit_sub (a b:ℝ×E8):flatSplit (a-b)=flatSplit a-flatSplit b:=by
  rcases a with ⟨a1,a2⟩
  rcases b with ⟨b1,b2⟩
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change flatSplit (a1-b1,a2-b2) 0=flatSplit (a1,a2) 0-flatSplit (b1,b2) 0
    rw [flatSplit_zero,flatSplit_zero,flatSplit_zero]
  · change flatSplit (a1-b1,a2-b2) j.succ=flatSplit (a1,a2) j.succ-flatSplit (b1,b2) j.succ
    rw [flatSplit_succ,flatSplit_succ,flatSplit_succ,PiLp.sub_apply]

theorem flatLorentz_sub (a b:Flat10):flatLorentz (a-b)=flatLorentz a-flatLorentz b:=by
  apply Prod.ext
  · rfl
  · change flatSplit (a.1.2-b.1.2,a.2-b.2)=flatSplit (a.1.2,a.2)-flatSplit (b.1.2,b.2)
    exact flatSplit_sub (a.1.2,a.2) (b.1.2,b.2)

def cartBoost (η:ℝ)(p:P10):P10:=flatLorentz (boost η (flatLorentz.symm p))

theorem cartBoost_preserving (η:ℝ):MeasurePreserving (cartBoost η):=
  flatLorentz_preserving.comp ((boost_preserving η).comp flatLorentz_preserving.symm)

theorem cartBoost_mass (η:ℝ)(p:P10):massSq (cartBoost η p)=massSq p:=by
  unfold cartBoost
  rw [flatMass_actual,boost_mass,←flatMass_actual,MeasurableEquiv.apply_symm_apply]

theorem cartBoost_diff (η:ℝ)(p q:P10):cartBoost η (p-q)=cartBoost η p-cartBoost η q:=by
  obtain ⟨a,rfl⟩:=flatLorentz.surjective p
  obtain ⟨b,rfl⟩:=flatLorentz.surjective q
  unfold cartBoost
  rw [←flatLorentz_sub,MeasurableEquiv.symm_apply_apply,map_sub,
    MeasurableEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply,flatLorentz_sub]

def originalWindow (q:P10)(U:Set (ℝ×ℝ)):Set P10:=
  {p|0<p.1 ∧ 0<(q-p).1 ∧ (massSq p,massSq (q-p))∈U}

theorem originalWindow_meas (q:P10){U:Set (ℝ×ℝ)}(hm:MeasurableSet U):MeasurableSet (originalWindow q U):=by
  have A:Continuous (massSq:P10→ℝ):=by unfold massSq;fun_prop
  have B:Continuous (fun p:P10=>(massSq p,massSq (q-p))):=A.prodMk (A.comp (continuous_const.sub continuous_id))
  have D:Continuous (fun p:P10=>(q-p).1):=continuous_fst.comp (continuous_const.sub continuous_id)
  exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_fst).inter
    ((measurableSet_lt (measurable_const (a:=(0:ℝ))) D.measurable).inter (B.measurable hm))

theorem originalWindow_flat (q p:Flat10)(U:Set (ℝ×ℝ)):
    flatLorentz p∈originalWindow (flatLorentz q) U↔p∈covWindow q U:=by
  change (0<p.1.1 ∧ 0<q.1.1-p.1.1 ∧
    (massSq (flatLorentz p),massSq (flatLorentz q-flatLorentz p))∈U) ↔ _
  rw [←flatLorentz_sub,flatMass_actual,flatMass_actual]
  rfl

theorem cartBoost_window_iff (η:ℝ)(q p:P10){U:Set (ℝ×ℝ)}(hu:U⊆Set.Ici (0:ℝ)×ˢ Set.Ici 0):
    cartBoost η p∈originalWindow (cartBoost η q) U↔p∈originalWindow q U:=by
  obtain ⟨a,rfl⟩:=flatLorentz.surjective p
  obtain ⟨b,rfl⟩:=flatLorentz.surjective q
  unfold cartBoost
  rw [MeasurableEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply,originalWindow_flat,
    originalWindow_flat,boost_window_iff η b a hu]

theorem actual_Lorentz_window (η:ℝ)(q:P10){U:Set (ℝ×ℝ)}(hm:MeasurableSet U)
    (hu:U⊆Set.Ici (0:ℝ)×ˢ Set.Ici 0)(F:P10→ℝ≥0∞)(fm:Measurable F):
    (∫⁻p in originalWindow q U,F (cartBoost η p))=
      ∫⁻p in originalWindow (cartBoost η q) U,F p:=by
  have E:cartBoost η⁻¹' (originalWindow (cartBoost η q) U)=originalWindow q U:=by
    ext p
    exact cartBoost_window_iff η q p hu
  simpa only [E] using (cartBoost_preserving η).setLIntegral_comp_preimage
    (originalWindow_meas (cartBoost η q) hm) fm

/-- Removing the radial origin excluded in the real polar chart changes
nothing in the original Cartesian Lebesgue integral. -/
theorem spatial_origin_null:(volume:Measure P10) {p|p.2=0}=0:=by
  have E:{p:P10|p.2=0}=Set.univ×ˢ ({0}:Set Ambient9):=by ext p;simp
  rw [E,show (volume:Measure P10)=(volume:Measure ℝ).prod (volume:Measure Ambient9) from rfl,
    Measure.prod_prod,measure_singleton,mul_zero]

theorem rest_original_window (Q:ℝ)(U:Set (ℝ×ℝ)):
    originalWindow (total Q) U=ᵐ[(volume:Measure P10)] cartWindow Q U:=by
  have H:∀ᵐ p:P10 ∂volume,p.2≠0:=by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using spatial_origin_null
  filter_upwards [H] with p hp
  have r:0<‖p.2‖:=norm_pos_iff.mpr hp
  change (0<p.1 ∧ 0<Q-p.1 ∧ (massSq p,massSq (total Q-p))∈U)↔
    (0<p.1 ∧ p.1<Q ∧ 0<‖p.2‖ ∧ (massSq p,massSq (total Q-p))∈U)
  simp [sub_pos,r]

#print axioms cartBoost_preserving
#print axioms cartBoost_mass
#print axioms actual_Lorentz_window
#print axioms rest_original_window
end AdS5CFT4.Perturbative.IIBCut
