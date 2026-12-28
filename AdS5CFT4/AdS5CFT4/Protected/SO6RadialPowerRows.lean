import AdS5CFT4.Protected.SO6SingletDoubleTrace
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def powerGradFactor(m:ℕ):P ι:=((m+1:ℕ):P ι)*K^m
lemma grad_K_power(b:F)(m:ℕ):grad6 b ((K:P ι)^(m+1))=powerGradFactor (ι:=ι) m • grad6 b (K:P ι):=by
 ext i j
 simp only [grad6,pcolor,pderiv_pow,powerGradFactor,Matrix.smul_apply,smul_eq_mul,Nat.add_sub_cancel]
lemma bracket_scaleL(c:P ι)(X Y:Matrix ι ι (P ι)):bracket (c • X) Y=c • bracket X Y:=by simp [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
lemma bracket_scaleR(c:P ι)(X Y:Matrix ι ι (P ι)):bracket X (c • Y)=c • bracket X Y:=by simp [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
lemma power_comm_cross(m:ℕ)(a b:F):
 (bracket (field (ι:=ι) a) (field b)*
  (bracket (grad6 a (K^(m+1))) (grad6 b K)+bracket (grad6 a K) (grad6 b (K^(m+1))))).trace=
 powerGradFactor (ι:=ι) m*(8*(bracket (field (ι:=ι) a) (field b)*bracket (field a) (field b)).trace):=by
 rw [grad_K_power,grad_K_power,bracket_scaleL,bracket_scaleR,←smul_add,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,pair_output]
lemma power_mixed_cross(m:ℕ)(q b:F):
 (bracket (field (ι:=ι) q) (grad6 b (K^(m+1)))*bracket (field q) (grad6 b K)).trace=
 powerGradFactor (ι:=ι) m*(4*(bracket (field (ι:=ι) q) (field b)*bracket (field q) (field b)).trace):=by
 rw [grad_K_power,bracket_scaleR,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,mixed_output]
/-- Both original BKS Hessian terms are included in the actual trace power step. -/
theorem actual_power_step(m:ℕ):fullVertex ((K:P ι)^(m+2))=
 K*fullVertex (K^(m+1))+K^(m+1)*fullVertex K+24*powerGradFactor m*(A-B):=by
 rw [show (K:P ι)^(m+2)=K^(m+1)*K by rw [pow_succ]]
 simp only [fullVertex,vertex_product,mixed_vertex_product,power_comm_cross,power_mixed_cross,←mul_sum,comm_trace_sum]
 ring
/-- Genuine original all-charge H₂ row, prior to restriction to trace-free fields. -/
theorem actual_K_power(m:ℕ):fullVertex ((K:P ι)^(m+2))=
 ((m+2:ℕ):P ι)*K^(m+1)*fullVertex K+12*((m+2:ℕ):P ι)*((m+1:ℕ):P ι)*K^m*(A-B):=by
 induction m with
 |zero=>rw [actual_power_step];norm_num [powerGradFactor] <;>ring
 |succ m ih=>
   rw [actual_power_step (m+1),ih]
   unfold powerGradFactor
   simp only [pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
   ring
theorem actual_K_power_eval(m:ℕ)(φ:P ι→+*ℂ)(tracefree:∀s:F,φ (field s).trace=0):
 φ (fullVertex (K^(m+2)))=12*(Fintype.card ι:ℂ)*((m+2:ℕ):ℂ)*(φ K)^(m+2)+12*((m+2:ℕ):ℂ)*((m+1:ℕ):ℂ)*(φ K)^m*φ (A-B):=by
 have H:φ (scalarLengthTwoOperator K)=12*(Fintype.card ι:ℂ)*φ K:=by
   simpa only [K,T,mixed_sum] using konishi_actual_finite_color φ tracefree
 have HK:φ (fullVertex K)=12*(Fintype.card ι:ℂ)*φ K:=by rw [fullVertex,comm_on_K,map_add,map_zero,zero_add,H]
 rw [actual_K_power]
 simp only [map_mul,map_add,map_pow,map_natCast,map_ofNat,HK]
 rw [show (φ K)^(m+2)=(φ K)^(m+1)*φ K by rw [pow_succ]]
 ring
#print axioms actual_power_step
#print axioms actual_K_power
#print axioms actual_K_power_eval
end AdS5CFT4.Protected.SixSinglet
