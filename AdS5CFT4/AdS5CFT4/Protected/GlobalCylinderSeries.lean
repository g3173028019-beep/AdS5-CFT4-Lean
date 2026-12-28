import AdS5CFT4.Protected.GlobalCylinderMultiplicity
import AdS5CFT4.Protected.GlobalCylinderAngularWord
import AdS5CFT4.Protected.TenGreenWeightedSeries
import AdS5CFT4.Moduli.D3GreenExpansion
/-! Actual convergent integer-Δ CFT cylinder two-point function
resolved into all regular angular/radial layers by a genuine
binomial Cauchy product and the checked finite weight decomposition.
No contour continuation, no assumed expansion coefficients. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Finset Complex
open scoped BigOperators

def seq(d:ℕ)(z:ℂ)(k:ℕ):ℂ:=(binom d k:ℂ)*z^k

lemma binomial_sum(d:ℕ){z:ℂ}(hz:‖z‖<1):
 HasSum (seq d z) (1/(1-z)^(d+2)):=by
 convert hasSum_choose_mul_geometric_of_norm_lt_one (d+1) hz using 1
 funext n
 unfold seq binom
 push_cast
 rw [Nat.add_assoc]

lemma physical_Cauchy(d:ℕ){z w:ℂ}(hz:‖z‖<1)(hw:‖w‖<1):
 HasSum (fun m=>∑j∈range (m+1),(binom d j:ℂ)*(binom d (m-j):ℂ)*(z^(m-j)*w^j))
  (1/((1-z)*(1-w))^(d+2)):=by
 have A:=binomial_sum d hw
 have B:=binomial_sum d hz
 have H:=AdS5CFT4.Protected.TenGreen.cauchy A B A.summable.norm B.summable.norm
 unfold AdS5CFT4.Protected.TenGreen.convolution at H
 convert H using 1
 · funext m
   rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   apply sum_congr rfl;intro j _;unfold seq;ring
 · rw [mul_pow,one_div,one_div,one_div,mul_inv_rev] <;>ring

lemma scale_word(l:ℕ)(r z w:ℂ):angularWord l (r*z) (r*w)=r^l*angularWord l z w:=by
 unfold angularWord
 rw [mul_sum]
 apply sum_congr rfl
 intro j hj
 have H:j≤l:=by simpa using hj
 rw [mul_pow,mul_pow]
 calc _=r^(l-j)*r^j*(z^(l-j)*w^j):=by ring
    _=_:=by rw [←pow_add,show l-j+j=l by omega]

lemma adjacent_cast(c:ℕ→ℝ)(n:ℕ):
 adjacent (fun j=>(c j:ℂ)) n=((adjacent c n:ℝ):ℂ):=by cases n <;>simp [adjacent]

def energyLayer(d m:ℕ)(r t:ℝ):ℝ:=
 ∑n∈range (m/2+1),cftCoeff d n (m-2*n)*gegenOne (m-2*n) t*r^m

lemma exact_energy_layer(d m:ℕ)(r t:ℝ)(z w:ℂ)(hs:z+w=2*(t:ℂ))(hp:z*w=1):
 (energyLayer d m r t:ℂ)=
 ∑j∈range (m+1),(binom d j:ℂ)*(binom d (m-j):ℂ)*(((r:ℂ)*z)^(m-j)*((r:ℂ)*w)^j):=by
 let c:ℕ→ℝ:=fun j=>binom d j*binom d (m-j)
 have H:∀j≤m,(c j:ℂ)=(c (m-j):ℂ):=by
   intro j hj
   dsimp [c]
   rw [show m-(m-j)=j by omega,mul_comm]
 have X:=finite_angular_expansion (fun j=>(c j:ℂ)) m ((r:ℂ)*z) ((r:ℂ)*w) H
 rw [show (∑j∈range (m+1),(binom d j:ℂ)*(binom d (m-j):ℂ)*(((r:ℂ)*z)^(m-j)*((r:ℂ)*w)^j))=
   ∑j∈range (m+1),(c j:ℂ)*(((r:ℂ)*z)^(m-j)*((r:ℂ)*w)^j) by
   apply sum_congr rfl;intro j _;simp [c]] -- equal to X's right side
 -- replace the exact finite shell decomposition
 rw [←X]
 unfold energyLayer
 push_cast
 apply sum_congr rfl
 intro n hn
 have Hn:2*n≤m:=by simp only [mem_range] at hn;omega
 rw [adjacent_cast,show adjacent c n=cftCoeff d n (m-2*n) from adjacent_physical d m n Hn,
   scale_word,true_word hs hp,gegenOne_cast]
 have P:((r:ℂ)*z)*((r:ℂ)*w)=(r:ℂ)^2:=by linear_combination (r:ℂ)^2*hp
 rw [P,←pow_mul]
 calc _=(cftCoeff d n (m-2*n):ℂ)*((gegenOne (m-2*n) t:ℝ):ℂ)*
     (r:ℂ)^(2*n+(m-2*n)):=by rw [show 2*n+(m-2*n)=m by omega]
      _=_:=by rw [pow_add];ring

/-- Genuine energy-grouped angular/radial expansion, absolutely
convergent as a series in total excitation m. Endpoints t=±1
are included without dividing by a sine. -/
theorem physical_CFT_series(d:ℕ){r t:ℝ}(hr:0<r)(hr1:r<1)(ht:|t|≤1):
 HasSum (fun m=>energyLayer d m r t) (1/(1-2*r*t+r^2)^(d+2)):=by
 let z:=AdS5CFT4.Moduli.Multipoles.phase t (1^2)
 obtain ⟨S,P,N⟩:=AdS5CFT4.Moduli.Multipoles.phase_properties (show 0≤(1:ℝ) by norm_num) ht
 change z+star z=2*(t:ℂ) at S
 have PP:z*star z=1:=by simpa [z] using P
 have NN:‖z‖=1:=N
 have hz:‖(r:ℂ)*z‖<1:=by simpa [norm_mul,NN,Real.norm_of_nonneg hr.le] using hr1
 have hw:‖(r:ℂ)*star z‖<1:=by simpa [norm_mul,NN,Real.norm_of_nonneg hr.le] using hr1
 have H:=physical_Cauchy d hz hw
 have E:(1-(r:ℂ)*z)*(1-(r:ℂ)*star z)=↑(1-2*r*t+r^2:ℝ):=by
   push_cast
   linear_combination -(r:ℂ)*S+(r:ℂ)^2*PP
 rw [E] at H
 simp_rw [←exact_energy_layer d _ r t z (star z) S PP] at H
 apply Complex.hasSum_ofReal.mp
 simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow] using H

#print axioms exact_energy_layer
#print axioms physical_CFT_series
end AdS5CFT4.Protected.GlobalCylinder
