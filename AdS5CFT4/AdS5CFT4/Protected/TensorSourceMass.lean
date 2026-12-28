import AdS5CFT4.Protected.TensorSourceFourth
/-! The selected real offdiagonal traceless rank-two source, with
polarization S₀₁=S₁₀=1 (norm²=2). Its integrated outgoing 01
component has unit rank-two source mass for any Δ≥4. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TensorSource
open Real MeasureTheory Filter
def normC(k:ℕ):ℝ:=((k:ℝ)+1)*((k:ℝ)-2)/π^2
def inversion(u:E4)(i j:Idx):ℝ:=MaxwellSource.eta i j-2*u i*u j/(1+‖u‖^2)
def profile(k:ℕ)(u:E4):ℝ:=normC k*MaxwellSource.scalar k u*(inversion u 0 0*inversion u 1 1+inversion u 0 1*inversion u 1 0)
lemma profile_read(k:ℕ)(u:E4):
 profile k u=normC k*((MaxwellSource.scalar k u-2*ProcaSource.moment k 0 0 u)-
 2*ProcaSource.moment k 1 1 u+8*four k 0 0 1 1 u):=by
 unfold profile inversion MaxwellSource.eta ProcaSource.moment four MaxwellSource.scalar
 norm_num
 have h:0<1+‖u‖^2:=by positivity
 rw [pow_add _ k 1,pow_add _ k 2]
 field_simp [h.ne'] <;>ring
lemma profileL1 {k:ℕ}(h:2<(k:ℝ)):Integrable (profile k):=by
 change Integrable (fun u=>profile k u)
 simp_rw [profile_read]
 exact ((((MaxwellSource.scalarL1 k h).sub ((ProcaSource.momentL1 h 0 0).const_mul 2)).sub ((ProcaSource.momentL1 h 1 1).const_mul 2)).add ((fourL1 h 0 0 1 1).const_mul 8)).const_mul _
theorem tensor_source_mass {k:ℕ}(h:2<(k:ℝ)):(∫u,profile k u)=1:=by
 simp_rw [profile_read]
 have A:=MaxwellSource.scalarL1 k h
 have B:Integrable (fun u=>2*ProcaSource.moment k 0 0 u):=(ProcaSource.momentL1 h 0 0).const_mul _
 have C:Integrable (fun u=>2*ProcaSource.moment k 1 1 u):=(ProcaSource.momentL1 h 1 1).const_mul _
 have D:Integrable (fun u=>8*four k 0 0 1 1 u):=(fourL1 h 0 0 1 1).const_mul _
 have AB:Integrable (fun u=>MaxwellSource.scalar k u-2*ProcaSource.moment k 0 0 u):=A.sub B
 have ABC:Integrable (fun u=>MaxwellSource.scalar k u-2*ProcaSource.moment k 0 0 u-2*ProcaSource.moment k 1 1 u):=AB.sub C
 rw [integral_const_mul,integral_add ABC D,integral_sub AB C,integral_sub A B,
     integral_const_mul,integral_const_mul,integral_const_mul,MaxwellSource.radial_mass k h,ProcaSource.diag_mass h,ProcaSource.diag_mass h,fourth_cross h]
 unfold normC
 have a:0<(k:ℝ):=by linarith
 have b:0<(k:ℝ)-1:=by linarith
 have c:0<(k:ℝ)-2:=by linarith
 have d:0<(k:ℝ)+1:=by linarith
 field_simp [a.ne',b.ne',c.ne',d.ne',pi_ne_zero] <;>ring
end AdS5CFT4.Protected.Witten.TensorSource
#print axioms AdS5CFT4.Protected.Witten.TensorSource.tensor_source_mass
