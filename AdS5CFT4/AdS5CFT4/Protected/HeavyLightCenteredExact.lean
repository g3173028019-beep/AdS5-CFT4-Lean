import AdS5CFT4.Protected.HeavyLightCenteredCCR
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset MvPolynomial Gaussian
open AdS5CFT4.Protected.BPSProductGradient (euler_measure)
open scoped Classical
variable {N:ℕ}
lemma center_derivative_stable(F:P N)(hf:∑i:Fin N,pderiv (i,i) F=0)(f:E N):
 (∑i:Fin N,pderiv (i,i) (pderiv f F))=0:=by
 calc
  _=pderiv f (∑i:Fin N,pderiv (i,i) F):=by
   rw [map_sum];apply sum_congr rfl;intro i _;exact pderiv_comm (i,i) f F
  _=0:=by rw [hf,map_zero]
lemma actual_center_derivative(F:P N)(hf:∑i:Fin N,pderiv (i,i) F=0)(e:E N):dr e F=pderiv e F:=by
 have D:(∑f:E N,C (δ e f)*pderiv f F)=pderiv e F:=by
  simp [δ,apply_ite,ite_mul,eq_comm]
 have T:(∑f:E N,C (τ f)*pderiv f F)=0:=by
  rw [Fintype.sum_prod_type];simpa [τ,apply_ite,ite_mul] using hf
 have S(f:E N):C (W e f)*pderiv f F=C (δ e f)*pderiv f F-C (τ e/(N:ℂ))*(C (τ f)*pderiv f F):=by
  rw [show W e f=δ e f-(τ e/(N:ℂ))*τ f by unfold W;ring,map_sub,map_mul];ring
 unfold dr
 simp_rw [S,sum_sub_distrib,←mul_sum,D,T,mul_zero,sub_zero]
lemma flat_euler{p:ℕ}(F:P N)(HF:F.IsHomogeneous p):
 (∑f:E N,inner (pderiv f F) (pderiv f F))=(p:ℂ)*inner F F:=
 (Fintype.sum_prod_type _).trans (euler_measure F HF)
/-- Original centered Hessian packet, exactly, for every positive homogeneous degree. -/
theorem heavy_packet_exact{p:ℕ}(hN:0<N)(hp:0<p)(F:P N)(HF:F.IsHomogeneous p)
 (hf:∑i:Fin N,pderiv (i,i) F=0):
 (∑f:E N,∑e:E N,inner (cr e*pderiv f F) (cr e*pderiv f F))=(p:ℂ)*((N:ℂ)^2+(p:ℂ)-2)*inner F F:=by
 have E(f:E N):(∑e:E N,inner (dr e (pderiv f F)) (dr e (pderiv f F)))=((p-1:ℕ):ℂ)*inner (pderiv f F) (pderiv f F):=by
  simp_rw [actual_center_derivative _ (center_derivative_stable F hf f)]
  exact flat_euler _ HF.pderiv
 simp_rw [actual_CCR_rank hN,E,sum_add_distrib,←mul_sum,flat_euler F HF]
 rw [Nat.cast_sub (show 1≤p by omega),Nat.cast_one];ring
#print axioms center_derivative_stable
#print axioms actual_center_derivative
#print axioms heavy_packet_exact
end AdS5CFT4.Protected.HeavyLightGram
