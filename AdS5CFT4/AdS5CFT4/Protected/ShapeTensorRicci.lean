import AdS5CFT4.Protected.ShapeTensorRR
/-! Internal TT row of the original linearized IIB Einstein equation
on the verified AdS5×S5 product. B is the actual covariant second
tensor jet, with constant-curvature commutator, and differentiated
trace and divergence constraints are explicit. The Ricci row is
the derivative of the original Levi-Civita connection difference
(D_k δΓ^k_ij−D_j δΓ^k_ik); the curvature coefficient is not imposed
as a tensor harmonic eigenvalue. External rough wave contributes
linearly and must still be solved. Reference: arXiv:1304.6729
equations (4.10)–(4.12), physical F5 convention. -/
noncomputable section
namespace AdS5CFT4.Protected.ShapeTensor.Ricci
open Finset
open scoped BigOperators
open RR
abbrev Bjet:=I→I→I→I→ℂ
def sphereCommutator(L:ℝ)(h:H)(a i b j:I):ℂ:=
 (1/(L:ℂ)^2)*((de a b:ℂ)*h i j-(de i b:ℂ)*h a j+
   (de a j:ℂ)*h b i-(de i j:ℂ)*h b a)
def gammaDerivative(B:Bjet)(a k i j:I):ℂ:=
 (B a i k j+B a j k i-B a k i j)/2
def linearRicci(B:Bjet)(boxA:H)(i j:I):ℂ:=
 (∑a:I,(gammaDerivative B a a i j-gammaDerivative B j a i a))-boxA i j/2
def roughSphere(B:Bjet)(i j:I):ℂ:=∑a:I,B a a i j
lemma commutator_trace(L:ℝ)(h:H)(hs:∀i j,h i j=h j i)(ht:trace h=0)(i j:I):
 (∑a:I,sphereCommutator L h a i a j)=5/(L:ℂ)^2*h i j:=by
 unfold sphereCommutator
 simp_rw [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib]
 have A:(∑a:I,(de a a:ℂ)*h i j)=5*h i j:=by simp [de,Finset.sum_const]
 have E:(∑a:I,(de i a:ℂ)*h a j)=h i j:=by simp [de,ite_mul,eq_comm]
 have F:(∑a:I,(de a j:ℂ)*h a i)=h j i:=by simp [de,ite_mul]
 rw [A,E,F,←mul_sum,show (∑a:I,h a a)=trace h from rfl,ht,←hs i j]
 ring
lemma cross_read(L:ℝ)(h:H)(B:Bjet)(hs:∀i j,h i j=h j i)(ht:trace h=0)
 (div:∀i j,∑a:I,B i a a j=0)
 (comm:∀a i b j,B a i b j-B i a b j=sphereCommutator L h a i b j)(i j:I):
 (∑a:I,B a i a j)=5/(L:ℂ)^2*h i j:=by
 have E(a:I):B a i a j=B i a a j+sphereCommutator L h a i a j:=by linear_combination comm a i a j
 simp_rw [E,sum_add_distrib,div,zero_add,commutator_trace L h hs ht]
theorem actual_linear_Einstein(L:ℝ)(h:H)(B:Bjet)(boxA:H)(hs:∀i j,h i j=h j i)(ht:trace h=0)
 (hB:∀a i b j,B a i b j=B a i j b)
 (div:∀i j,∑a:I,B i a a j=0)
 (dtrace:∀i j,∑a:I,B i j a a=0)
 (comm:∀a i b j,B a i b j-B i a b j=sphereCommutator L h a i b j)(i j:I):
 linearRicci B boxA i j=(10/(L:ℂ)^2*h i j-roughSphere B i j-boxA i j)/2:=by
 have F(a:I):gammaDerivative B j a i a=B j i a a/2:=by
   unfold gammaDerivative;rw [hB j a a i];ring
 unfold linearRicci
 simp_rw [F,gammaDerivative,←sub_div,←sum_div,sum_sub_distrib,sum_add_distrib]
 rw [cross_read L h B hs ht div comm i j,cross_read L h B hs ht div comm j i,dtrace,←hs i j]
 unfold roughSphere;ring
def originalRow(L:ℝ)(h:H)(B:Bjet)(boxA:H)(i j:I):ℂ:=
 linearRicci B boxA i j+stress (4/(L:ℂ)) h i j
theorem physical_TT_row{L:ℝ}(hL:0<L)(h:H)(B:Bjet)(boxA:H)(hs:∀i j,h i j=h j i)(ht:trace h=0)
 (hB:∀a i b j,B a i b j=B a i j b)
 (div:∀i j,∑a:I,B i a a j=0)
 (dtrace:∀i j,∑a:I,B i j a a=0)
 (comm:∀a i b j,B a i b j-B i a b j=sphereCommutator L h a i b j)(i j:I):
 originalRow L h B boxA i j=(2/(L:ℂ)^2*h i j-roughSphere B i j-boxA i j)/2:=by
 rw [originalRow,actual_linear_Einstein L h B boxA hs ht hB div dtrace comm,physical_tracefree _ _ ht hs]
 field_simp [(show (L:ℂ)≠0 by exact_mod_cast hL.ne')] <;>ring
end AdS5CFT4.Protected.ShapeTensor.Ricci
#print axioms AdS5CFT4.Protected.ShapeTensor.Ricci.actual_linear_Einstein
#print axioms AdS5CFT4.Protected.ShapeTensor.Ricci.physical_TT_row
