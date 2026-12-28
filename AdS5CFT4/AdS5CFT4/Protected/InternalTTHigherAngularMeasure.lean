import AdS5CFT4.Protected.InternalTTScalarChart
import AdS5CFT4.Protected.InternalTTAllHigherModes
/-! Original compact angular norm and nonzero two-scalar derivative
vertex for every selected internal TT harmonic k=q+2. The complex
highest-weight ambient tensor A^q V⊗V is literally the earlier
stereographic field times 2^q, not a new independent model. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.InternalTT.Cubic
open Complex Real MeasureTheory Finset
open RoundFive InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm
open AdS5CFT4.Moduli.IIB.RR

def ambientHigher(q:ℕ)(x:Chart6)(i j:Axis):ℂ:=A x^q*(V x i*V x j)

lemma actual_chart_A(y:Chart):A (cart y)=2*selectedY 1 y:=by
 rw [a_read]
 unfold selectedY term invPower
 rw [den_real]
 unfold cart stereo numerator zc
 simp only [Pi.smul_apply,smul_eq_mul,pow_one]
 have D:den y=1+∑j:Idx,y j^2:=by unfold den δdot;simp [pow_two]
 rw [←D]
 push_cast
 ring

theorem actual_higher_pullback(q:ℕ)(y:Chart)(i j:Idx):
 A (sphereCart (globalPoint y))^q*ambientPull y i*ambientPull y j=
 (2:ℂ)^q*scaledTensor (selectedY q) i j y:=by
 rw [actual_global_cart,actual_chart_A,mul_pow,actual_tensor_seed_pullback,actual_tensor_seed_pullback]
 unfold scaledTensor tensor selectedY term invPower
 simp only [pow_one,mul_pow]
 ring

def higherNorm(q:ℕ):ℝ:=
 ∫s:RoundFive.S,∑i:Axis,∑j:Axis,normSq (ambientHigher q (sphereCart s) i j) ∂angular

lemma higher_point_norm(q:ℕ)(x:Chart6):
 (∑i:Axis,∑j:Axis,normSq (ambientHigher q x i j))=
 4*normSq (A x)^q*(normSq (A x)+normSq (B x))^2:=by
 simp only [ambientHigher,normSq_mul,map_pow normSq,←mul_sum]
 have H:=actual_tensor_hermitian_norm x
 simp only [normSq_mul,←mul_sum] at H
 rw [mul_assoc,H]
 ring

theorem measured_higher_norm(q:ℕ):higherNorm q=8*Real.pi^3/(((q:ℝ)+1)*((q:ℝ)+4)):=by
 unfold higherNorm
 simp_rw [higher_point_norm,A_global,B_global]
 have E(s:RoundFive.S):
  4*normSq (s.val 0)^q*(normSq (s.val 0)+normSq (s.val 1))^2=
  4*(normSq (s.val 0)^(q+2)*normSq (s.val 1)^0)+
  8*(normSq (s.val 0)^(q+1)*normSq (s.val 1)^1)+
  4*(normSq (s.val 0)^q*normSq (s.val 1)^2):=by
   simp [pow_add];ring
 simp_rw [E]
 have J:=integral_add (((int_plane (q+2) 0).const_mul 4).add ((int_plane (q+1) 1).const_mul 8))
   ((int_plane q 2).const_mul 4)
 simp only [Pi.add_apply] at J
 rw [J,integral_add ((int_plane (q+2) 0).const_mul 4) ((int_plane (q+1) 1).const_mul 8),
     integral_const_mul,integral_const_mul,integral_const_mul,
     measured_two_plane_moment,measured_two_plane_moment,measured_two_plane_moment]
 simp only [Nat.add_zero,show q+1+1+2=q+4 by omega,show q+2+2=q+4 by omega,
   Nat.factorial_zero,Nat.factorial_one]
 have H1:(q+1).factorial=(q+1)*q.factorial:=Nat.factorial_succ _
 have H2:(q+2).factorial=(q+2)*(q+1)*q.factorial:=by
   rw [show q+2=(q+1)+1 by omega,Nat.factorial_succ,H1];ring
 have H4:(q+4).factorial=(q+4)*(q+3)*(q+2)*(q+1)*q.factorial:=by
   rw [show q+4=(q+3)+1 by omega,Nat.factorial_succ,show q+3=(q+2)+1 by omega,
       Nat.factorial_succ,H2];ring
 rw [H2,H1,H4]
 norm_num
 push_cast
 field_simp [show (q.factorial:ℝ)≠0 by positivity,show (q:ℝ)+1≠0 by positivity,
  show (q:ℝ)+2≠0 by positivity,show (q:ℝ)+3≠0 by positivity,show (q:ℝ)+4≠0 by positivity]
 ring

def higherVertex(q:ℕ)(x:Chart6):ℂ:=
 ∑i:Axis,∑j:Axis,ambientHigher q x i j*tangentGrad ac6 (q+2) x i*tangentGrad bc6 2 x j

lemma higher_vertex_factor(q:ℕ)(x:Chart6):higherVertex q x=A x^q*angularVertex (q+2) 2 x:=by
 unfold higherVertex ambientHigher angularVertex
 simp_rw [mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem true_higher_vertex_density(q:ℕ)(x:Chart6):
 higherVertex q x= -8*((q:ℂ)+2)*(normSq (A x)^(q+1)*normSq (B x):ℝ):=by
 rw [higher_vertex_factor,angular_product,show q+2=(q+1)+1 by omega,
   tangent_contraction ac6 (q+1),tangent_contraction bc6 1,
   dot_ac,dot_bc,ac_read,bc_read]
 push_cast
 rw [normSq_eq_conj_mul_self,normSq_eq_conj_mul_self,mul_pow,pow_succ (A x) q]
 ring

theorem measured_higher_vertex(q:ℕ):
 (∫s:RoundFive.S,higherVertex q (sphereCart s) ∂angular)=
 (-16*(Real.pi:ℂ)^3)/(((q:ℂ)+3)*((q:ℂ)+4)):=by
 simp_rw [true_higher_vertex_density,A_global,B_global]
 rw [integral_const_mul,integral_complex_ofReal]
 have E:=measured_two_plane_moment (q+1) 1
 simp only [pow_one] at E
 rw [E]
 push_cast
 have H:(q+1+1+2).factorial=(q+4)*(q+3)*(q+2)*(q+1).factorial:=by
   rw [show q+1+1+2=((q+1)+1+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ];ring
 rw [H]
 norm_num
 push_cast
 field_simp [show ((q+1).factorial:ℂ)≠0 by positivity,show (q:ℂ)+2≠0 by exact_mod_cast (show (q:ℝ)+2≠0 by positivity),
   show (q:ℂ)+3≠0 by exact_mod_cast (show (q:ℝ)+3≠0 by positivity),show (q:ℂ)+4≠0 by exact_mod_cast (show (q:ℝ)+4≠0 by positivity)]
 ring

#print axioms actual_higher_pullback
#print axioms measured_higher_norm
#print axioms measured_higher_vertex
end AdS5CFT4.Protected.KK.InternalTT.Cubic
