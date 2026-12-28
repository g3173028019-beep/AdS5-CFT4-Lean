import AdS5CFT4.Moduli.SpatialCircleStringTension
import AdS5CFT4.Moduli.SpatialCircleStress
/-! Two distinct classical external-electric thresholds in the confining
soliton, for a finite probe radius R. Lower is the independently measured
long-connected-string tension T_F a(H); upper is the local D3 electric
DBI degeneracy T_F a(R). The original neutral N=4 Poincaré background
has no such nonzero lower confinement threshold. No instanton rate or
quantum pair creation theorem asserted. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle.String
open Real Filter Set Matrix
open scoped Topology

def lowerField(α L H:ℝ):ℝ:=stringTension α*horizontal L H
def upperField(α L R:ℝ):ℝ:=stringTension α*horizontal L R

def probeDBI(L H R α E:ℝ):Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℝ:=
  Matrix.fromBlocks !![lDiag L H R 0,stringScale α*E;-stringScale α*E,lDiag L H R 1]
    0 0 !![lDiag L H R 2,0;0,lDiag L H R 3]

theorem actual_DBI_det(L H R α E:ℝ):
    -(probeDBI L H R α E).det=
      horizontal L R*F L H R*((horizontal L R)^2-(stringScale α*E)^2):=by
  unfold probeDBI
  rw [det_fromBlocks_zero₂₁,det_fin_two_of,det_fin_two_of]
  norm_num [lDiag,metricDiag,AdS5CFT4.SUSY.SpatialSoliton.gDiag,horizontal]
  ring

theorem DBI_real_nondegenerate {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(ep:0≤E):
    0< -(probeDBI L H R α E).det ↔ E<upperField α L R:=by
  have a:0<horizontal L R:=by unfold horizontal;positivity [hp.trans hr]
  have fp:=lapse_pos lp hp hr
  have sp:=stringScale_pos ap
  rw [actual_DBI_det,mul_pos_iff_of_pos_left (mul_pos a fp),sub_pos,
    sq_lt_sq₀ (mul_nonneg sp.le ep) a.le]
  unfold upperField stringTension
  rw [mul_comm (stringScale α) E,show (stringScale α)⁻¹*horizontal L R=
    horizontal L R/stringScale α by ring]
  exact (lt_div_iff₀ sp).symm

theorem thresholds_separated {L H R α:ℝ}(lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α):
    0<lowerField α L H ∧ lowerField α L H<upperField α L R:=by
  have tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  unfold lowerField upperField horizontal
  constructor
  · positivity
  · exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (pow_lt_pow_left₀ hr hp.le (by decide:2≠0)) (sq_pos_of_pos lp)) tp

/-- The bare connected energy measured on a finite D3 probe and then
tilted by the external field. The same renEnergy used for large UV
separation is restored by the actual constant mass subtraction 2R. -/
def tiltedPotential(α L H R E ell:ℝ):ℝ:=
  stringTension α*(measuredLength L H R ell+2*R)-E*ell

theorem confining_below_threshold {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(sub:E<lowerField α L H):
    Tendsto (tiltedPotential α L H R E) atTop atTop:=by
  have tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  let a:=lowerField α L H-E
  let B:=stringTension α*(2*R-8*H/3)
  have apos:0<a:=sub_pos.mpr sub
  have t:Tendsto (fun x:ℝ=>a*x+B) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop apos)
  apply tendsto_atTop_mono' _ _ t
  filter_upwards [eventually_ge_atTop (4*L^2/(3*H))] with ell hlarge
  have h:=mul_le_mul_of_nonneg_left (all_lower lp hp hr hlarge) tp.le
  unfold tiltedPotential a B lowerField
  linarith

private theorem find_floor_for_field {L H R α E:ℝ}
    (hr:H<R)(sub:lowerField α L H<E):
    ∃m>H,m<R ∧ lowerField α L m<E:=by
  have hc:Continuous (lowerField α L):=by unfold lowerField horizontal;fun_prop
  have hf:∀ᶠ m:ℝ in 𝓝[>] H,lowerField α L m<E:=
    ((hc.continuousAt (x:=H)).tendsto.eventually_lt_const sub).filter_mono nhdsWithin_le_nhds
  have hg:∀ᶠ m:ℝ in 𝓝[>] H,m<R:=(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  have hh:∀ᶠ m:ℝ in 𝓝[>] H,m∈Ioi H:=self_mem_nhdsWithin
  obtain ⟨m,h₁,h₂,h₃⟩:=(hh.and (hg.and hf)).exists
  exact ⟨m,h₁,h₂,h₃⟩

theorem separation_allowed_above_lower {L H R α E:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(sup:lowerField α L H<E):
    Tendsto (tiltedPotential α L H R E) atTop atBot:=by
  obtain ⟨m,hm,mr,hE⟩:=find_floor_for_field hr sup
  have tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  let a:=E-lowerField α L m
  let B:=stringTension α*(2*R+2*H^4/(3*Black.wcut H m*m^3))
  have apos:0<a:=sub_pos.mpr hE
  have t:Tendsto (fun x:ℝ=>a*x-B) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop apos)
  apply tendsto_neg_atTop_iff.mp
  apply tendsto_atTop_mono' _ _ t
  filter_upwards [eventually_ge_atTop (4*L^2/(3*H))] with ell hlarge
  have h:=mul_le_mul_of_nonneg_left (all_upper lp hp hm mr.le hlarge) tp.le
  unfold tiltedPotential a B lowerField
  linarith

/-- At and above the local DBI critical field, the perfectly horizontal
finite-probe string is an admissible path. Its tilted energy already
never exceeds zero (so no positive connected-graph minimum barrier).
This comparison does not assume an extremizing graph exists. -/
theorem no_barrier_above_upper {L H R α E ell:ℝ}
    (lp:0<L)(hp:0<H)(hr:H<R)(ap:0<α)(ep:0≤ell)(sup:upperField α L R≤E):
    tiltedPotential α L H R E ell≤0:=by
  have tp:0<stringTension α:=inv_pos.mpr (stringScale_pos ap)
  have bb:BddBelow (energySet L H R ell):=⟨-8*R/3,by
    rintro z ⟨u,rfl⟩
    have h:=path_calibrated_bound lp hp u
    have m0:0≤horizontal L u.m:=by unfold horizontal;positivity
    linarith [mul_nonneg m0 ep,u.mLE]⟩
  let rect:=rectangularPath (L:=L) hp hr le_rfl ep
  have h:measuredLength L H R ell≤renLength rect:=csInf_le bb ⟨rect,rfl⟩
  have hrect:renLength rect=horizontal L R*ell-2*R:=by
    simp [rect,renLength,rectangularPath]
  rw [hrect] at h
  have e:=mul_le_mul_of_nonneg_left h tp.le
  have d:=mul_le_mul_of_nonneg_right sup ep
  unfold tiltedPotential upperField at *
  linarith

#print axioms thresholds_separated
#print axioms DBI_real_nondegenerate
#print axioms confining_below_threshold
#print axioms separation_allowed_above_lower
#print axioms no_barrier_above_upper
end AdS5CFT4.Moduli.SpatialCircle.String
