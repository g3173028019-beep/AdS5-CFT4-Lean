import AdS5CFT4.Protected.HeavyLightQuadraticH2
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset MvPolynomial Gaussian
open AdS5CFT4.Protected.BPSProductGradient (euler_measure)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj inner_add_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}
def δ(e f:E N):ℂ:=if e=f then 1 else 0
def τ(e:E N):ℂ:=if e.1=e.2 then 1 else 0
def W(e f:E N):ℂ:=δ e f-τ e*τ f/(N:ℂ)
def cr(e:E N):P N:=∑f:E N,C (W e f)*X f
def dr(e:E N)(F:P N):P N:=∑f:E N,C (W e f)*pderiv f F
lemma W_real(e f:E N):conj (W e f)=W e f:=by unfold W δ τ;split_ifs <;>simp [map_natCast,map_div₀]
lemma actual_adjoint_center(e:E N)(F G:P N):inner (cr e*F) G=inner F (dr e G):=by
 unfold cr dr;rw [sum_mul,inner_sum_left,inner_sum_right];apply sum_congr rfl;intro f _
 rw [mul_assoc,inner_scalarL,W_real,actual_adjoint,inner_scalarR]
lemma partial_cr(e f:E N):pderiv f (cr e)=C (W e f):=by simp [cr,pderiv_C_mul,pderiv_X,Pi.single_apply,eq_comm]
def coeffNorm(e:E N):ℂ:=∑f:E N,W e f*W e f
lemma centered_CCR(e:E N)(F:P N):dr e (cr e*F)=C (coeffNorm e)*F+cr e*dr e F:=by
 unfold dr
 simp only [pderiv_mul,partial_cr]
 have J(f:E N):C (W e f)*(C (W e f)*F+cr e*pderiv f F)=C (W e f*W e f)*F+cr e*(C (W e f)*pderiv f F):=by rw [map_mul];ring
 simp_rw [J,sum_add_distrib,←sum_mul,←map_sum,←mul_sum,coeffNorm]
lemma τ_sq(e:E N):(τ e)^2=τ e:=by unfold τ;split_ifs <;>norm_num
lemma delta_sq(e f:E N):(δ e f)^2=δ e f:=by unfold δ;split_ifs <;>norm_num
lemma τ_sum:(∑e:E N,τ e)=(N:ℂ):=by rw [Fintype.sum_prod_type];simp [τ]
lemma δ_sum(e:E N):(∑f:E N,δ e f)=1:=by simp [δ]
lemma mixed_sieve(e:E N):(∑f:E N,δ e f*τ f)=τ e:=by simp [δ,ite_mul,eq_comm]
lemma coeff_read(hN:0<N)(e:E N):coeffNorm e=1-τ e/(N:ℂ):=by
 have Cn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have K(f:E N):W e f*W e f=(δ e f)^2- (2*τ e/N)*(δ e f*τ f)+(τ e)^2/(N:ℂ)^2*(τ f)^2:=by unfold W;ring
 unfold coeffNorm;simp only [K,delta_sq,τ_sq,sum_sub_distrib,sum_add_distrib,←mul_sum,δ_sum,mixed_sieve,τ_sum]
 by_cases h:e.1=e.2 <;>simp [τ,h] <;>field_simp [Cn] <;>ring
lemma center_rank(hN:0<N):(∑e:E N,coeffNorm e)=(N:ℂ)^2-1:=by
 simp_rw [coeff_read hN,sum_sub_distrib,←sum_div,τ_sum]
 simp [Fintype.card_prod,pow_two,Nat.cast_mul,show (N:ℂ)≠0 by exact_mod_cast hN.ne']
lemma one_center_norm(e:E N)(F:P N):
 inner (cr e*F) (cr e*F)=inner (dr e F) (dr e F)+coeffNorm e*inner F F:=by
 rw [actual_adjoint_center,centered_CCR,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scalarR]
 have A:=actual_adjoint_center e (dr e F) F
 have B:inner F (cr e*dr e F)=inner (dr e F) (dr e F):=by
  have E:=congrArg conj A
  simpa only [inner_conj] using E
 rw [B];ring
theorem actual_CCR_rank(hN:0<N)(F:P N):
 (∑e:E N,inner (cr e*F) (cr e*F))=(∑e:E N,inner (dr e F) (dr e F))+((N:ℂ)^2-1)*inner F F:=by
 simp_rw [one_center_norm,sum_add_distrib,←sum_mul,center_rank hN]
lemma nn(F:P N):0≤(inner F F).re:=by
 by_cases h:F=0
 · subst F;simp [Gaussian.inner_coeff]
 · exact (Gaussian.self_pos F h).le
theorem actual_CCR_lower(hN:0<N)(F:P N):
 ((N:ℝ)^2-1)*(inner F F).re≤(∑e:E N,inner (cr e*F) (cr e*F)).re:=by
 have H:0≤(∑e:E N,inner (dr e F) (dr e F)).re:=by
  rw [Complex.re_sum];exact sum_nonneg (fun e _=>nn _)
 rw [actual_CCR_rank hN,Complex.add_re]
 have E:((N:ℂ)^2-1)=(((N:ℝ)^2-1:ℝ):ℂ):=by push_cast;rfl
 rw [E,Complex.re_ofReal_mul];linarith
theorem heavy_packet_lower{p:ℕ}(hN:0<N)(F:P N)(HF:F.IsHomogeneous p):
 ((N:ℝ)^2-1)*(p:ℝ)*(inner F F).re≤(∑f:E N,∑e:E N,inner (cr e*pderiv f F) (cr e*pderiv f F)).re:=by
 have H:=sum_le_sum (fun (f: E N) (_:f∈univ)=>actual_CCR_lower hN (pderiv f F))
 simp_rw [←mul_sum] at H
 have Euler:=congrArg Complex.re (euler_measure F HF)
 simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at Euler
 change (∑i:Fin N,∑j:Fin N,inner (pderiv (i,j) F) (pderiv (i,j) F)).re=(p:ℝ)*(inner F F).re at Euler
 have P:(∑f:E N,inner (pderiv f F) (pderiv f F))=(∑i:Fin N,∑j:Fin N,inner (pderiv (i,j) F) (pderiv (i,j) F)):=Fintype.sum_prod_type _
 rw [←P] at Euler
 have R:(∑f:E N,(inner (pderiv f F) (pderiv f F)).re)=(p:ℝ)*(inner F F).re:=by simpa only [Complex.re_sum] using Euler
 rw [R] at H
 rw [Complex.re_sum];linarith only [H]
/-- Algebraic physical variance read, conditional on measured normalized second moment. -/
theorem variance_read{N p:ℕ}(hN:2≤N)(hp:0<p)(hpN:p≤N)(second:ℝ)
 (H:8*(p:ℝ)+16*(p:ℝ)^2/((N:ℝ)^2-1)≤second):
 0<8*(p:ℝ)-16*(p:ℝ)^2/(((N:ℝ)^2-1)^2)∧
 8*(p:ℝ)-16*(p:ℝ)^2/(((N:ℝ)^2-1)^2)≤second-(4*(N:ℝ)*(p:ℝ)/((N:ℝ)^2-1))^2:=by
 have A:(2:ℝ)≤N:=by exact_mod_cast hN
 have B:0<(p:ℝ):=by exact_mod_cast hp
 have Cn:(p:ℝ)≤N:=by exact_mod_cast hpN
 let d:ℝ:=(N:ℝ)^2-1
 have D:0<d:=by dsimp[d];nlinarith
 have K:(N:ℝ)+1≤d:=by dsimp[d];nlinarith [mul_nonneg (show 0≤(N:ℝ)-2 by linarith) (show 0≤(N:ℝ)+1 by linarith)]
 have T:2*(p:ℝ)<d^2:=by nlinarith [pow_le_pow_left₀ (show 0≤(N:ℝ)+1 by positivity) K 2]
 change 0<8*(p:ℝ)-16*(p:ℝ)^2/d^2 ∧ 8*(p:ℝ)-16*(p:ℝ)^2/d^2≤second-(4*(N:ℝ)*(p:ℝ)/d)^2
 constructor
 · have R:0<1-2*(p:ℝ)/d^2:=sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))
   calc
    _<8*(p:ℝ)*(1-2*(p:ℝ)/d^2):=mul_pos (by positivity) R
    _=_:=by ring
 · have E:8*(p:ℝ)+16*(p:ℝ)^2/d-(4*(N:ℝ)*(p:ℝ)/d)^2=8*(p:ℝ)-16*(p:ℝ)^2/d^2:=by field_simp [D.ne'];dsimp[d];ring
   rw [←E];exact sub_le_sub_right H _
#print axioms actual_CCR_rank
#print axioms heavy_packet_lower
#print axioms variance_read
end AdS5CFT4.Protected.HeavyLightGram
