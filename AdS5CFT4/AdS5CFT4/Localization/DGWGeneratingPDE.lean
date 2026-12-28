import AdS5CFT4.Localization.DGWGeneratingWeight
/-! # Actual DGW closed generating function PDE
Dorigoni--Green--Wen--Xie arXiv:2210.14038 Eq.2.2,2.5.
Work only on its actual positive real branch. The differential
equation is derived using literal successive derivatives and the
independent cleared polynomial identity. Equivalence with finite
rank Jacobi-polynomial Taylor coefficients is a separate claim,
not assumed in this differential verification. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.DGWGeneratingAlgebra
def gen(t z:ℝ):ℝ:=W t z*P t z
def gt(t z:ℝ):ℝ:=W t z*(Pt t z+ht t z*P t z)
def gz(t z:ℝ):ℝ:=W t z*(Pz t z+hz t z*P t z)
def gtt(t z:ℝ):ℝ:=W t z*(Ptt t z+2*ht t z*Pt t z+(ht t z^2+htt t z)*P t z)
def gzz(t z:ℝ):ℝ:=W t z*(Pzz t z+2*hz t z*Pz t z+(hz t z^2+hzz t z)*P t z)

theorem closed{t z:ℝ}(H:0<A z)(B:0<D t z):gen t z=
  3*t*z^2*((t-3)*(3*t-1)*(t+1)^2-z*(t+3)*(3*t+1)*(t-1)^2)/
    (2*(A z)^(3/2:ℝ)*(D t z)^(7/2:ℝ)):=by
  rw [gen,W,original_P,show (-3/2:ℝ)= -(3/2) by ring,show (-7/2:ℝ)= -(7/2) by ring,
    Real.rpow_neg H.le,Real.rpow_neg B.le]
  ring
theorem gen_t{t z:ℝ}(B:0<D t z):HasDerivAt (fun u↦gen u z) (gt t z) t:=by
  apply ((W_t B).fun_mul (P_t t z)).congr_deriv
  unfold gt;ring
theorem gen_z{t z:ℝ}(H:0<A z)(B:0<D t z):HasDerivAt (gen t) (gz t z) z:=by
  apply ((W_z H B).fun_mul (P_z t z)).congr_deriv
  unfold gz;ring
theorem gt_t{t z:ℝ}(B:0<D t z):HasDerivAt (fun u↦gt u z) (gtt t z) t:=by
  have T:=(Pt_t t z).fun_add ((ht_t B).fun_mul (P_t t z))
  apply ((W_t B).fun_mul T).congr_deriv
  unfold gtt;ring
theorem gz_z{t z:ℝ}(H:0<A z)(B:0<D t z):HasDerivAt (gz t) (gzz t z) z:=by
  have T:=(Pz_z t z).fun_add ((hz_z H B).fun_mul (P_z t z))
  apply ((W_z H B).fun_mul T).congr_deriv
  unfold gzz;ring
theorem true_gtt{t z:ℝ}(B:0<D t z):deriv (fun u↦deriv (fun v↦gen v z) u) t=gtt t z:=by
  have N:∀ᶠu in 𝓝 t,0<D u z:=(D_t t z).continuousAt.eventually (Ioi_mem_nhds B)
  have E:(fun u↦deriv (fun v↦gen v z) u)=ᶠ[𝓝 t](fun u↦gt u z):=N.mono (fun _ h↦(gen_t h).deriv)
  rw [E.deriv_eq,(gt_t B).deriv]
theorem true_gzz{t z:ℝ}(H:0<A z)(B:0<D t z):deriv (deriv (gen t)) z=gzz t z:=by
  have N:∀ᶠu in 𝓝 z,0<A u:=(A_D z).continuousAt.eventually (Ioi_mem_nhds H)
  have M:∀ᶠu in 𝓝 z,0<D t u:=(D_z t z).continuousAt.eventually (Ioi_mem_nhds B)
  have E:deriv (gen t)=ᶠ[𝓝 z]gz t:=(N.and M).mono (fun _ ⟨h,b⟩↦(gen_z h b).deriv)
  rw [E.deriv_eq,(gz_z H B).deriv]

theorem gt_num{t z:ℝ}(B:0<D t z):gt t z=W t z*Nt t z/(2*D t z):=by
  unfold gt ht Nt;field_simp [B.ne'] <;>ring
theorem gtt_num{t z:ℝ}(B:0<D t z):gtt t z=W t z*Ntt t z/(4*D t z^2):=by
  unfold gtt ht htt Ntt;field_simp [B.ne'] <;>ring
theorem gz_num{t z:ℝ}(H:0<A z)(B:0<D t z):gz t z=W t z*Nz t z/(2*A z*D t z):=by
  unfold gz hz Nz;field_simp [H.ne',B.ne'] <;>ring
theorem gzz_num{t z:ℝ}(H:0<A z)(B:0<D t z):gzz t z=W t z*Nzz t z/(4*A z^2*D t z^2):=by
  unfold gzz hz hzz Nzz;field_simp [H.ne',B.ne'] <;>ring

theorem verified_pde{t z:ℝ}(H:0<A z)(B:0<D t z):
 z*(t^2*gtt t z+2*t*gt t z)=
   2*(1+z+z^2)*gen t z+2*z*(z-1)*(2*z+1)*gz t z+z^2*(z-1)^2*gzz t z:=by
  rw [gt_num B,gtt_num B,gz_num H B,gzz_num H B,gen]
  have J:=congrArg (fun x:ℝ↦W t z*x/(4*D t z^2)) (cleared_equation t z)
  change W t z*(_)/(4*D t z^2)=W t z*(_)/(4*D t z^2) at J
  calc
    _ = W t z*(z*(t^2*Ntt t z+4*t*D t z*Nt t z))/(4*D t z^2):=by
      field_simp [B.ne'] <;>ring
    _ = W t z*(8*D t z^2*(1+z+z^2)*P t z-4*z*(2*z+1)*D t z*Nz t z+z^2*Nzz t z)/(4*D t z^2):=J
    _ = _ :=by
      have E:z-1= -(A z):=by unfold A;ring
      rw [E]
      field_simp [H.ne',B.ne'] <;>ring

theorem physical_pde{t z:ℝ}(H:0<A z)(B:0<D t z):
 z*(t^2*deriv (fun u↦deriv (fun v↦gen v z) u) t+2*t*deriv (fun u↦gen u z) t)=
   2*(1+z+z^2)*gen t z+2*z*(z-1)*(2*z+1)*deriv (gen t) z+
   z^2*(z-1)^2*deriv (deriv (gen t)) z:=by
 rw [true_gtt B,(gen_t B).deriv,(gen_z H B).deriv,true_gzz H B]
 exact verified_pde H B
#print axioms closed
#print axioms true_gtt
#print axioms true_gzz
#print axioms physical_pde
end AdS5CFT4.Localization.DGWGeneratingAlgebra
