import AdS5CFT4.Gauge.NonlinearFGLogMetric
import AdS5CFT4.Gauge.NonlinearFGRadialRicci
/-! Original radial Einstein normalized residual of a genuine
matrix log FG jet. Its logarithmic trace and finite trace
coefficients are forced by the actual source behavior.
Higher omitted geometric terms are explicitly assumed to be
o(1) in this normalized residual (controlled FG C² remainder).
No continuation of a guessed asymptotic solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Filter Set Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (plain_square_limit z2_log_zero)
open scoped BigOperators Topology
def scaledRic(h k ell:M)(z:ℝ):ℝ:=
    -((gInv h k ell z*DDPath k ell z).trace)/2+
    ((gInv h k ell z*DPath h k ell z)*(gInv h k ell z*DPath h k ell z)).trace/4
theorem normalized_original_excess {z:ℝ}(zp:0<z)(h k ell:M)(DX:I→M)(gp:0<(gPath h k ell z).det)
    (hs:∀i j:I,h i j=h j i)(ks:∀i j:I,k i j=k j i)(es:∀i j:I,ell i j=ell j i)
    (xs:∀p i j,DX p i j=DX p j i):
    (originalRicZZ z (gPath h k ell z) (gInv h k ell z) (gD h k ell z) DX
      (Bder z (gInv h k ell z) (gD h k ell z) (gDD h k ell z))+4/z^2)/z^2=scaledRic h k ell z:=by
  have E:gInv h k ell z*gPath h k ell z=1:=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr gp.ne')
  have G:∀i j:I,gPath h k ell z i j=gPath h k ell z j i:=by
    intro i j;unfold gPath;simp only [Matrix.add_apply,Matrix.smul_apply]
    rw [show (1:M) i j=(1:M) j i by simp [Matrix.one_apply,eq_comm],hs i j,ks i j,es i j]
  have D:∀i j:I,gD h k ell z i j=gD h k ell z j i:=by
    intro i j;simp [gD,hs i j,ks i j,es i j,Matrix.add_apply,Matrix.smul_apply]
  rw [actual_radial_Einstein_excess zp _ _ _ _ DX E G D xs,actual_metric_second_shape zp h k ell]
  rw [(actual_metric_shapes h k ell z).2]
  unfold scaledRic
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  field_simp [zp.ne'] <;>ring
theorem trace_continuous:Continuous (fun A:M=>A.trace):=by
  unfold Matrix.trace Matrix.diag;fun_prop
theorem trace_mul_limit {A B:ℝ→M}{A0 B0:M}{l:Filter ℝ}
    (a:Tendsto A l (𝓝 A0))(b:Tendsto B l (𝓝 B0)):
    Tendsto (fun z=>(A z*B z).trace) l (𝓝 ((A0*B0).trace)):=by
  exact trace_continuous.continuousAt.tendsto.comp (a.mul b)
def Aoff(h k ell:M)(z:ℝ):M:=(z^2)⁻¹•(gInv h k ell z-1)
theorem Aoff_trace_identity {z:ℝ}(zp:0<z)(h k ell L:M):
    (gInv h k ell z*L).trace=L.trace+z^2*(Aoff h k ell z*L).trace:=by
  unfold Aoff
  simp only [Matrix.smul_mul,sub_mul,one_mul,Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul]
  field_simp [zp.ne'] <;>ring
theorem actual_radial_log_limit(h k ell:M):
    Tendsto (fun z=>scaledRic h k ell z+4*ell.trace*log z) (𝓝[>] (0:ℝ))
      (𝓝 (-4*k.trace-3*ell.trace+(h*h).trace)):=by
  have AK:=trace_mul_limit (gInv_limit h k ell) (tendsto_const_nhds (x:=k))
  have AL:=trace_mul_limit (gInv_limit h k ell) (tendsto_const_nhds (x:=ell))
  rw [one_mul] at AK AL
  have Off:=trace_mul_limit (gInv_offset_limit h k ell) (tendsto_const_nhds (x:=ell))
  have OffL: Tendsto (fun z=>z^2*log z*(Aoff h k ell z*ell).trace) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [Aoff,zero_mul] using z2_log_zero.mul Off
  have D:=(gInv_limit h k ell).mul (DPath_limit h k ell)
  rw [one_mul] at D
  have DS:=trace_mul_limit D D
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul] at DS
  have F:=(AK.const_mul (-4)).sub (AL.const_mul 3) |>.sub (OffL.const_mul 4) |>.add (DS.div_const 4)
  simp only [mul_zero,sub_zero] at F
  norm_num at F ⊢
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold scaledRic DDPath
  simp only [mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  have P:=Aoff_trace_identity zp0 h k ell ell
  rw [P]
  ring
theorem actual_forced_radial_trace(h k ell:M)(m:ℝ)(rem:ℝ→ℝ)
    (R:Tendsto rem (𝓝[>] (0:ℝ)) (𝓝 0))
    (E:∀ᶠ z in 𝓝[>] (0:ℝ),scaledRic h k ell z=m+rem z):
    ell.trace=0∧-4*k.trace+(h*h).trace=m:=by
  have L:=actual_radial_log_limit h k ell
  have I:Tendsto (fun z=>(log z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0):=
    tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have A:Tendsto (fun z=>(scaledRic h k ell z+4*ell.trace*log z)*(log z)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using L.mul I
  have B:=((R.const_add m).mul I).add_const (4*ell.trace)
  simp only [mul_zero,zero_add] at B
  have C:Tendsto (fun z=>(scaledRic h k ell z+4*ell.trace*log z)*(log z)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (4*ell.trace)):=by
    apply B.congr'
    filter_upwards [E,self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with z e zp zu
    have L0:log z≠0:=(log_neg zp zu).ne
    rw [e]
    field_simp [L0]
    <;>ring
  have Q:=tendsto_nhds_unique C A
  have T:ell.trace=0:=by linarith
  rw [T] at L
  simp at L
  have B0:Tendsto (fun z=>scaledRic h k ell z) (𝓝[>] (0:ℝ)) (𝓝 m):=by
    have U:=R.const_add m
    simp only [add_zero] at U
    exact U.congr' (E.mono (fun z e=>e.symm))
  have V:=tendsto_nhds_unique L B0
  exact ⟨T,by linarith⟩
#print axioms normalized_original_excess
#print axioms actual_radial_log_limit
#print axioms actual_forced_radial_trace
end AdS5CFT4.Gauge.NonlinearFG
