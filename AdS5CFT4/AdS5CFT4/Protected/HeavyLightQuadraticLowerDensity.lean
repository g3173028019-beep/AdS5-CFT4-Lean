import AdS5CFT4.Protected.HeavyLightCenteredCCR
noncomputable section
namespace AdS5CFT4.Protected.HeavyLightGram
open Finset Matrix MvPolynomial Gaussian
open AdS5CFT4.Protected.BPSProductGradient (grad)
open scoped Classical ComplexConjugate
variable {N:ℕ}
def mag(z:ℂ):ℝ:=z.re^2+z.im^2
lemma mag_nn(z:ℂ):0≤mag z:=by unfold mag;positivity
lemma mag_coe(z:ℂ):conj z*z=(mag z:ℂ):=by
 apply Complex.ext
 · change (conj z*z).re=mag z; simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mag];ring
 · change (conj z*z).im=0; simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im];ring
lemma mag_mul(z w:ℂ):mag (z*w)=mag z*mag w:=by simp only [mag,Complex.mul_re,Complex.mul_im];ring
lemma mag_nat(n:ℕ):mag (n:ℂ)=(n:ℝ)^2:=by simp [mag]
lemma mag_dot(U:M N):dot U U=((∑i:Fin N,∑j:Fin N,mag (U i j):ℝ):ℂ):=by
 simp only [dot,mag_coe,Complex.ofReal_sum]
lemma dot_reverse(U V:M N):dot V U=conj (dot U V):=by
 simp only [dot,map_sum,map_mul,Complex.conj_conj];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma trace_CS(U:M N):mag (Matrix.trace U)≤(N:ℝ)*(∑i:Fin N,∑j:Fin N,mag (U i j)):=by
 have R:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin N=>(1:ℝ)) (fun i=>(U i i).re)
 have I:=sum_mul_sq_le_sq_mul_sq univ (fun _:Fin N=>(1:ℝ)) (fun i=>(U i i).im)
 simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at R I
 have H:mag (Matrix.trace U)≤(N:ℝ)*(∑i:Fin N,mag (U i i)):=by
  simp only [mag,Matrix.trace,Matrix.diag,Complex.re_sum,Complex.im_sum,sum_add_distrib,mul_add];linarith
 refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
 apply sum_le_sum;intro i _;exact single_le_sum (f:=fun j:Fin N=>mag (U i j)) (fun j _=>mag_nn _) (mem_univ i)
lemma eval_cr(e:E N)(z:E N→ℂ):eval z (cr e)=center (light z) e.1 e.2:=by
 have J:(∑f:E N,δ e f*z f)=z e:=by simp [δ,ite_mul,eq_comm]
 have K:(∑f:E N,τ f*z f)=Matrix.trace (light z):=by rw [Fintype.sum_prod_type];simp [τ,Matrix.trace,Matrix.diag,light,ite_mul]
 calc
  _=∑f:E N,(δ e f*z f-(τ e/(N:ℂ))*(τ f*z f)):=by
   simp only [cr,W,map_sum,map_mul,eval_C,eval_X];apply sum_congr rfl;intro f _;ring
  _=z e-(τ e/(N:ℂ))*Matrix.trace (light z):=by rw [sum_sub_distrib,←mul_sum,J,K]
  _=_:=by simp [center,light,Matrix.one_apply,τ,smul_eq_mul] <;>split_ifs <;> ring
lemma trace_euler{p:ℕ}(F:P N)(HF:F.IsHomogeneous p)(hz:∑i:Fin N,pderiv (i,i) F=0)(z:E N→ℂ):
 Matrix.trace (center (light z)*heavyA F z)=(p:ℂ)*eval z F:=by
 have H:Matrix.trace (light z*heavyA F z)=(p:ℂ)*eval z F:=by
  change (∑i:Fin N,∑j:Fin N,z (i,j)*eval z (pderiv (i,j) F))=_
  have P:(∑e:E N,z e*eval z (pderiv e F))=(∑i:Fin N,∑j:Fin N,z (i,j)*eval z (pderiv (i,j) F)):=Fintype.sum_prod_type _
  rw [←P]
  have Euler:(∑e:E N,X e*pderiv e F)=C (p:ℂ)*F:=by simpa [nsmul_eq_mul] using HF.sum_X_mul_pderiv
  have E0:=congrArg (eval z) Euler
  simpa only [map_sum,map_mul,eval_X,eval_C] using E0
 unfold center;rw [sub_mul,Matrix.smul_mul,one_mul,Matrix.trace_sub,Matrix.trace_smul,A_trace F hz z,smul_zero,sub_zero,H]
def rho(F:P N)(z:E N→ℂ):ℝ:=mag (eval z F)
def packetDensity(F:P N)(z:E N→ℂ):ℝ:=∑f:E N,∑e:E N,rho (cr e*pderiv f F) z
lemma packet_read(F:P N)(z:E N→ℂ):packetDensity F z=(∑i:Fin N,∑j:Fin N,mag (center (light z) i j))*(∑i:Fin N,∑j:Fin N,mag (heavyA F z i j)):=by
 simp only [packetDensity,rho,map_mul,mag_mul,eval_cr]
 calc
  _=(∑e:E N,mag (center (light z) e.1 e.2))*(∑f:E N,mag (eval z (pderiv f F))):=by simp_rw [←sum_mul,←mul_sum] <;>ring
  _=_:=by
   have R(i j:Fin N):heavyA F z i j=eval z (pderiv (j,i) F):=rfl
   simp only [Fintype.sum_prod_type,R]
   rw [sum_comm (f:=fun i j:Fin N=>mag (eval z (pderiv (i,j) F)))]
/-- True pointwise measured H² dominates two Euler traces and centered packet. -/
theorem actual_lower_density{p:ℕ}(F:P N)(HF:F.IsHomogeneous p)(hz:∑i:Fin N,pderiv (i,i) F=0)(z:E N→ℂ):
 16*(2*(p:ℝ)^2*rho F z+packetDensity F z)≤(H2local F z).re:=by
 let Z:=center (light z);let A:=heavyA F z;let U:=Z*A
 have T:Matrix.trace U=(p:ℂ)*eval z F:=trace_euler F HF hz z
 have Q:mag (Matrix.trace U)=(p:ℝ)^2*rho F z:=by rw [T,mag_mul,mag_nat];rfl
 have H:=trace_CS U
 have D:0≤mag (dot Z A):=mag_nn _
 change _≤(16*((N:ℂ)*dot U U+conj (Matrix.trace U)*Matrix.trace U+dot Z Z*dot A A+dot Z A*dot A Z)).re
 rw [mag_dot U,mag_dot Z,mag_dot A,dot_reverse Z A,mul_comm (dot Z A) (conj (dot Z A)),mag_coe (Matrix.trace U),mag_coe (dot Z A),Q,packet_read]
 simp only [←Complex.ofReal_ofNat,←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]
 rw [Q] at H
 change 16*(2*(p:ℝ)^2*rho F z+(∑i:Fin N,∑j:Fin N,mag (Z i j))*(∑i:Fin N,∑j:Fin N,mag (A i j)))≤_
 linarith
#print axioms trace_CS
#print axioms trace_euler
#print axioms packet_read
#print axioms actual_lower_density
end AdS5CFT4.Protected.HeavyLightGram
