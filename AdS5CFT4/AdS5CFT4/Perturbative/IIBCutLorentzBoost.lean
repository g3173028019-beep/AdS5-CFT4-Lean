import AdS5CFT4.Perturbative.IIBCutAngularBase
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A true Lorentz boost of the original integration variables:
isolate time plus one longitudinal spatial coordinate and leave the
eight transverse spectator coordinates unchanged. Its determinant-one
linear map preserves actual ten-dimensional Lebesgue measure; the
original two mass-squares and future causal conditions are invariant.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Real Metric Matrix
open scoped Matrix ENNReal

abbrev Flat10 := (ℝ×ℝ)×E8

def flatLorentz : Flat10 ≃ᵐ P10 :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr flatSplit)

theorem flatLorentz_preserving:MeasurePreserving flatLorentz:=
  volume_preserving_prodAssoc.trans ((MeasurePreserving.id volume).prod flatSplit_preserving)

def flatMass (p:Flat10):ℝ:=p.1.1^2-p.1.2^2-‖p.2‖^2

theorem flatMass_actual(p:Flat10):massSq (flatLorentz p)=flatMass p:=by
  change p.1.1^2-‖flatSplit (p.1.2,p.2)‖^2=flatMass p
  rw [flatSplit_norm,sq_sqrt (by positivity)]
  unfold flatMass;ring

def boostPlane (η:ℝ):(ℝ×ℝ)→L[ℝ](ℝ×ℝ):=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![cosh η,sinh η;sinh η,cosh η]).toContinuousLinearMap

theorem boostPlane_apply (η:ℝ)(p:ℝ×ℝ):
    boostPlane η p=(cosh η*p.1+sinh η*p.2,sinh η*p.1+cosh η*p.2):=by
  unfold boostPlane
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  rfl

theorem boost_det(η:ℝ):(boostPlane η).det=1:=by
  unfold boostPlane
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of,←pow_two]
  exact cosh_sq_sub_sinh_sq η

theorem boostPlane_preserving(η:ℝ):MeasurePreserving (boostPlane η):=by
  refine ⟨(boostPlane η).continuous.measurable,?_⟩
  have h:LinearMap.det ((boostPlane η):ℝ×ℝ→ₗ[ℝ]ℝ×ℝ)≠0:=by
    change (boostPlane η).det≠0
    rw [boost_det];norm_num
  change Measure.map (⇑((boostPlane η):ℝ×ℝ→ₗ[ℝ]ℝ×ℝ)) volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume:Measure (ℝ×ℝ)) h]
  change ENNReal.ofReal |(boostPlane η).det⁻¹| • (volume:Measure (ℝ×ℝ))=volume
  rw [boost_det];simp

def boost(η:ℝ):Flat10→L[ℝ]Flat10:=(boostPlane η).prodMap (ContinuousLinearMap.id ℝ E8)

theorem boost_apply(η:ℝ)(p:Flat10):
    boost η p=((cosh η*p.1.1+sinh η*p.1.2,sinh η*p.1.1+cosh η*p.1.2),p.2):=by
  change (boostPlane η p.1,p.2)=_
  rw [boostPlane_apply]

theorem boost_preserving(η:ℝ):MeasurePreserving (boost η):=
  (boostPlane_preserving η).prod (MeasurePreserving.id volume)

theorem boost_mass(η:ℝ)(p:Flat10):flatMass (boost η p)=flatMass p:=by
  rw [boost_apply]
  unfold flatMass
  dsimp
  calc
    _=(cosh η^2-sinh η^2)*(p.1.1^2-p.1.2^2)-‖p.2‖^2:=by ring
    _=_:=by rw [cosh_sq_sub_sinh_sq,one_mul]

theorem boost_inverse(η:ℝ)(p:Flat10):boost (-η) (boost η p)=p:=by
  rw [boost_apply,boost_apply,cosh_neg,sinh_neg]
  apply Prod.ext
  · apply Prod.ext
    · change cosh η*(cosh η*p.1.1+sinh η*p.1.2)+(-sinh η)*(sinh η*p.1.1+cosh η*p.1.2)=p.1.1
      calc
        _=(cosh η^2-sinh η^2)*p.1.1:=by ring
        _=_:=by rw [cosh_sq_sub_sinh_sq,one_mul]
    · change (-sinh η)*(cosh η*p.1.1+sinh η*p.1.2)+cosh η*(sinh η*p.1.1+cosh η*p.1.2)=p.1.2
      calc
        _=(cosh η^2-sinh η^2)*p.1.2:=by ring
        _=_:=by rw [cosh_sq_sub_sinh_sq,one_mul]
  · rfl

theorem boost_future(η:ℝ)(p:Flat10)(ht:0<p.1.1)(hm:0≤flatMass p):
    0<(boost η p).1.1:=by
  unfold flatMass at hm
  have H:|p.1.2|≤p.1.1:=by
    have G:p.1.2^2≤p.1.1^2:=by nlinarith [sq_nonneg ‖p.2‖]
    rw [←sq_abs p.1.2] at G
    by_contra! h
    have K:0<(|p.1.2|-p.1.1)*(|p.1.2|+p.1.1):=mul_pos (sub_pos.mpr h) (by positivity)
    nlinarith
  have A:|sinh η| * |p.1.2|≤|sinh η| * p.1.1:=mul_le_mul_of_nonneg_left H (abs_nonneg _)
  have B:|sinh η| * p.1.1<cosh η*p.1.1:=mul_lt_mul_of_pos_right (abs_sinh_lt_cosh η) ht
  have C:-(|sinh η| * |p.1.2|)≤sinh η*p.1.2:=by
    rw [←abs_mul];exact neg_abs_le _
  rw [boost_apply]
  dsimp
  linarith

/-- A semi-positive constraint window approaching the two future null
shells. The nonnegative mass-square condition ensures future energies
are preserved at every finite regulator window under the boost. -/
def covWindow(q:Flat10)(U:Set (ℝ×ℝ)):Set Flat10:=
  {p|0<p.1.1 ∧ 0<(q-p).1.1 ∧ (flatMass p,flatMass (q-p))∈U}

theorem covWindow_meas(q:Flat10){U:Set (ℝ×ℝ)}(hm:MeasurableSet U):
    MeasurableSet (covWindow q U):=by
  have A:Continuous (flatMass:Flat10→ℝ):=by unfold flatMass;fun_prop
  have B:Continuous (fun p:Flat10=>(flatMass p,flatMass (q-p))):=A.prodMk (A.comp (continuous_const.sub continuous_id))
  have C:Continuous (fun p:Flat10=>p.1.1):=continuous_fst.comp continuous_fst
  have D:Continuous (fun p:Flat10=>(q-p).1.1):=C.comp (continuous_const.sub continuous_id)
  exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) C.measurable).inter
    ((measurableSet_lt (measurable_const (a:=(0:ℝ))) D.measurable).inter (B.measurable hm))

theorem boost_window_to (η:ℝ)(q p:Flat10){U:Set (ℝ×ℝ)}(hu:U⊆Set.Ici (0:ℝ)×ˢ Set.Ici 0)
    (hp:p∈covWindow q U):boost η p∈covWindow (boost η q) U:=by
  have hs:=hu hp.2.2
  refine ⟨boost_future η p hp.1 hs.1,?_,?_⟩
  · rw [←map_sub]
    exact boost_future η (q-p) hp.2.1 hs.2
  · change (flatMass (boost η p),flatMass (boost η q-boost η p))∈U
    rw [←map_sub,boost_mass,boost_mass]
    exact hp.2.2

theorem boost_window_iff (η:ℝ)(q p:Flat10){U:Set (ℝ×ℝ)}(hu:U⊆Set.Ici (0:ℝ)×ˢ Set.Ici 0):
    boost η p∈covWindow (boost η q) U ↔ p∈covWindow q U:=by
  constructor
  · intro H
    have K:=boost_window_to (-η) (boost η q) (boost η p) hu H
    simpa only [boost_inverse] using K
  · exact boost_window_to η q p hu

theorem genuine_boost_window_integral(η:ℝ)(q:Flat10){U:Set (ℝ×ℝ)}(hm:MeasurableSet U)
    (hu:U⊆Set.Ici (0:ℝ)×ˢ Set.Ici 0)(F:Flat10→ℝ≥0∞)(fm:Measurable F):
    (∫⁻p in covWindow q U,F (boost η p))=
      ∫⁻p in covWindow (boost η q) U,F p:=by
  have E:(boost η)⁻¹' (covWindow (boost η q) U)=covWindow q U:=by
    ext p
    exact boost_window_iff η q p hu
  simpa only [E] using (boost_preserving η).setLIntegral_comp_preimage (covWindow_meas (boost η q) hm) fm

#print axioms flatMass_actual
#print axioms boost_det
#print axioms boost_mass
#print axioms boost_future
#print axioms genuine_boost_window_integral
end AdS5CFT4.Perturbative.IIBCut
