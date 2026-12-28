import AdS5CFT4.Gauge.CoulombDiskJostIR
/-! The physical unit source is the original Maxwell A_y field,
not the Schrödinger field. This is the actual UV limit before
any holographic retarded prescription or counterterm choice. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Set Filter
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent
open scoped Topology ComplexConjugate
def weightCompact (L a q z:ℝ):ℝ:=W L a q z*(1-compactCoord (k L a) z)
theorem actual_compact_weights {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    weightCompact L a 2 z=4*k L a*L*Real.exp (-2*k L a*z) ∧
    weightCompact L a (-4) z=4*k L a*L*Real.exp (-2*k L a*z)*Real.cosh (k L a*z)^4:=by
  let t:=k L a*z
  have E:1-compactCoord (k L a) z=4*Real.sinh t*Real.cosh t*Real.exp (-2*t):=by
    have X:compactCoord (k L a) z=(Real.exp t)⁻¹^4:=by
      unfold compactCoord
      rw [show -4*k L a*z= -(4*t) by dsimp [t];ring,Real.exp_neg,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      norm_num
    have Y:Real.exp (-2*t)=(Real.exp t)⁻¹^2:=by
      rw [show -2*t= -(2*t) by ring,Real.exp_neg,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      norm_num
    rw [X,Y,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
    field_simp [(Real.exp_pos t).ne'];ring
  have H:k L a*L=a/L:=by unfold k;field_simp [hl.ne']
  unfold weightCompact
  rw [(explicit_weights hl ha hz).1,(explicit_weights hl ha hz).2,E]
  change (a/L)/(Real.sinh t*Real.cosh t)*(4*Real.sinh t*Real.cosh t*Real.exp (-2*t))=_∧ _
  have P:0<Real.sinh t:=Real.sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have Q:0<Real.cosh t:=Real.cosh_pos _
  have J:Real.exp (-2*t)=Real.exp (-2*k L a*z):=by congr 1;dsimp [t];ring
  rw [J,mul_assoc (4:ℝ) (k L a) L,H]
  -- Both explicit weights now use the same finite cutoff factor.
  dsimp [t] at P Q ⊢
  constructor <;>field_simp [P.ne',Q.ne',hl.ne'] <;>ring
theorem compact_weight_UV {L a:ℝ}(hl:0<L)(ha:0<a)(q:ℝ)(hq:q=2∨q= -4):
    Tendsto (weightCompact L a q) (𝓝[>] (0:ℝ)) (𝓝 (4*k L a*L)):=by
  rcases hq with rfl|rfl
  · have C:ContinuousAt (fun z:ℝ=>4*k L a*L*Real.exp (-2*k L a*z)) 0:=by fun_prop
    have D:=C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
    simp at D
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [neg_mul] using (actual_compact_weights hl ha hz).1.symm
  · have C:ContinuousAt (fun z:ℝ=>4*k L a*L*Real.exp (-2*k L a*z)*Real.cosh (k L a*z)^4) 0:=by fun_prop
    have D:=C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
    simp at D
    apply D.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [neg_mul] using (actual_compact_weights hl ha hz).2.symm
def physicalJost(L a q p z:ℝ):ℂ:=(rescale L a q z:ℂ)*jost (k L a) p z
def sourceAmp(L a p:ℝ):ℂ:=uvAmp p/(Real.sqrt (4*k L a*L):ℂ)
theorem realPref_sqrt {s:ℝ}(h:s<1):realPref s=(1/(Real.sqrt (1-s)):ℝ):=by
  unfold realPref
  rw [show -(Real.log (1-s):ℂ)/2=((-(Real.log (1-s)/2):ℝ):ℂ) by push_cast;ring,←Complex.ofReal_exp]
  congr 1
  rw [←Real.log_sqrt (sub_pos.mpr h).le,Real.exp_neg,Real.exp_log (Real.sqrt_pos.2 (sub_pos.mpr h))]
  simp [one_div]
theorem actual_source_factor {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q p:ℝ):
    physicalJost L a q p z=phase (k L a) p z*H p (compactCoord (k L a) z)/
        (Real.sqrt (weightCompact L a q z):ℂ):=by
  have h:0<1-compactCoord (k L a) z:=sub_pos.mpr (compactCoord_lt (kpos hl ha) hz)
  have Wp:0<W L a q z:=by unfold W;positivity
  have R:0<rescale L a q z:=by unfold rescale;positivity
  have N:=physical_norm L a q z 1
  simp at N
  have N':rescale L a q z*Real.sqrt (W L a q z)=1:=by
    have S:Real.sqrt (W L a q z)^2=W L a q z:=Real.sq_sqrt Wp.le
    have P:0≤rescale L a q z*Real.sqrt (W L a q z):=by positivity
    apply (sq_eq_sq₀ P zero_le_one).mp
    rw [mul_pow,S,mul_comm];simpa using N
  unfold physicalJost weightCompact
  rw [actual_jost_factor,amp,realPref_sqrt (sub_pos.mp h),Real.sqrt_mul Wp.le]
  have Q: (Real.sqrt (1-compactCoord (k L a) z):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne'
  have WQ:(Real.sqrt (W L a q z):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 Wp).ne'
  have P:=congrArg Complex.ofReal N'
  push_cast at P ⊢
  field_simp [Q,WQ]
  linear_combination phase (k L a) p z*H p (compactCoord (k L a) z)*P
theorem actual_compact_UV {κ:ℝ}(kp:0<κ):
    Tendsto (compactCoord κ) (𝓝[>] (0:ℝ)) (𝓝[<] 1):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (compactCoord κ) 0:=by unfold compactCoord;fun_prop
    simpa [compactCoord] using C.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact compactCoord_lt kp hz
theorem actual_UV_source {L a p:ℝ}(hl:0<L)(ha:0<a)(pp:0<p)(q:ℝ)(hq:q=2∨q= -4):
    Tendsto (physicalJost L a q p) (𝓝[>] (0:ℝ)) (𝓝 (sourceAmp L a p)):=by
  have A:=actual_gauss_Abel pp |>.comp (actual_compact_UV (kpos hl ha))
  have Q:ContinuousAt (phase (k L a) p) 0:=by unfold phase;fun_prop
  have B:= Q.tendsto.mono_left (nhdsWithin_le_nhds :𝓝[>] (0:ℝ)≤𝓝 0)
  have E:phase (k L a) p 0=1:=by simp [phase]
  rw [E] at B
  have D:=Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sqrt.continuousAt.tendsto.comp (compact_weight_UV hl ha q hq))
  have V:((Real.sqrt (4*k L a*L):ℝ):ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity [kpos hl ha])).ne'
  have C: Tendsto (fun z=>phase (k L a) p z*H p (compactCoord (k L a) z)/
                    (Real.sqrt (weightCompact L a q z):ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (sourceAmp L a p)):=by
    have J:=(B.mul A).div D V
    simp only [one_mul] at J
    exact J.congr (fun z=>rfl)
  apply C.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actual_source_factor hl ha hz q p).symm
#print axioms actual_source_factor
#print axioms actual_UV_source
end AdS5CFT4.Gauge.CoulombDiskJost
