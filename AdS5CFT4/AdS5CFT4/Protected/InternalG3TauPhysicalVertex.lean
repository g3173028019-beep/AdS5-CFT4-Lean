import AdS5CFT4.Protected.InternalG3TauCubicSlots
import AdS5CFT4.Protected.InternalG3TauDivergence
/-! Bind original increasing-slot G3 derivative to the physical
Poincare AdS5 metric-density current. Time is coordinate 0,
radial z is coordinate 4. Angular data are independently real
curl modes in the old IIBInternalScalarMass and AngularModes;
their exact exterior-derivative and signed mass formulas are
the explicit physical premises, not derived from this vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau
open Finset Complex Matrix
open scoped Classical
def oneForm(f:Scalar)(x:Coord)(I:Slot):ℂ:=
 ∑i:Idx,if I={i} then pd f x i else 0
def zeroForm(f:Scalar)(x:Coord)(I:Slot):ℂ:=if I=∅ then f x else 0
lemma one_read(f:Scalar)(x:Coord)(i:Idx):oneForm f x {i}=pd f x i:=by
 simp [oneForm]

theorem actual_external_gradient(a:ℝ)(f g:Scalar)(x:Coord):
 pairA a 1 (oneForm f x) (oneForm g x)=
 ∑i:Idx,eps {i}*pd f x i*pd g x i/(a:ℂ)^2:=by
 have H(I:Slot):(if I.card=1 then eps I*oneForm f x I*oneForm g x I/((a:ℂ)^2)^1 else 0)=
   ∑i:Idx,if I={i} then eps {i}*pd f x i*pd g x i/(a:ℂ)^2 else 0:=by
   by_cases J:I.card=1
   · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp J
     simp [one_read]
   · rw [if_neg J]
     symm
     apply sum_eq_zero;intro i _
     have E:I≠{i}:=by intro A;apply J;rw [A,card_singleton]
     rw [if_neg E]
 unfold pairA
 simp_rw [H]
 rw [sum_comm]
 apply sum_congr rfl;intro i _
 simp

theorem actual_external_zero(a:ℝ)(f g:Scalar)(x:Coord):
 pairA a 0 (zeroForm f x) (zeroForm g x)=f x*g x:=by
 unfold pairA zeroForm
 simp [card_eq_zero,eps]

def warp(L:ℝ)(x:Coord):ℝ:=L/(x 4)
def rho(L:ℝ)(x:Coord):ℂ:=(warp L x:ℂ)^5
def weights(L:ℝ)(i:Idx)(x:Coord):ℂ:=eps {i}*(warp L x:ℂ)^3

def metricDiag(L:ℝ)(x:Coord):Matrix Idx Idx ℂ:=diagonal (fun i=>eps {i}*(warp L x:ℂ)^2)
def inverseDiag(L:ℝ)(x:Coord):Matrix Idx Idx ℂ:=diagonal (fun i=>eps {i}/(warp L x:ℂ)^2)
lemma eps_sq(i:Idx):eps {i}^2=1:=by unfold eps;split_ifs <;>norm_num
theorem actual_metric_inverse(L:ℝ)(x:Coord)(H:L≠0)(Z:x 4≠0):
 metricDiag L x*inverseDiag L x=1:=by
 have A:(warp L x:ℂ)≠0:=by exact_mod_cast (div_ne_zero H Z)
 unfold metricDiag inverseDiag
 rw [diagonal_mul_diagonal]
 ext i j
 by_cases E:i=j
 · subst j
   simp only [diagonal_apply_eq,one_apply_eq]
   calc
     _=eps {i}^2:=by field_simp [A] <;>ring
     _=1:=eps_sq i
 · simp [diagonal_apply_ne,one_apply_ne,E]
theorem actual_density_gradient(L:ℝ)(x:Coord)(H:L≠0)(Z:x 4≠0)(f g:Scalar):
 rho L x*pairA (warp L x) 1 (oneForm f x) (oneForm g x)=gradDensity (weights L) f g x:=by
 have A:(warp L x:ℂ)≠0:=by exact_mod_cast (div_ne_zero H Z)
 rw [actual_external_gradient]
 unfold rho gradDensity weights
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 field_simp [A] <;>ring

/-- Selected true G3·G3 cubic with the opposite internal signed
curl branches and a τ singlet, retaining every original slot.
Multiplication by the remaining sphere-volume factor and its
genuine angular norm is independent of the AdS coordinates. -/
theorem true_physical_vertex_divergence(L mu b:ℝ)(x:Coord)
 (H:L≠0)(Z:x 4≠0)(hb:b≠0)
 (t f g:Scalar)(W V D E:Coeff)
 (plus:∀J:Slot,J.card=3→D J=I*(mu:ℂ)*star2 b W J)
 (minus:∀J:Slot,J.card=3→E J=I*(-(mu:ℂ))*star2 b V J)
 (ht:Differentiable ℝ t)(hf:Differentiable ℝ f)(hg:Differentiable ℝ g)
 (ht1:∀i:Idx,DifferentiableAt ℝ (flux (weights L) t i) x)
 (hf1:∀i:Idx,DifferentiableAt ℝ (flux (weights L) f i) x)
 (hg1:∀i:Idx,DifferentiableAt ℝ (flux (weights L) g i) x)
 (et:boxDensity (weights L) t x=0)
 (ef:boxDensity (weights L) f x=rho L x*((mu^2+4*mu/L:ℝ):ℂ)*f x)
 (eg:boxDensity (weights L) g x=rho L x*((mu^2-4*mu/L:ℝ):ℂ)*g x):
 rho L x*t x*bilinear10 (warp L x) b
    (actualG (oneForm f x) W (zeroForm f x) D)
    (actualG (oneForm g x) V (zeroForm g x) E)=
 pairS b 2 W V*(currentDiv (weights L) t f g x/2):=by
 rw [actual_bilinear_split,opposite_curl_pair b mu hb W V D E plus minus,actual_external_zero]
 have Q:=actual_density_gradient L x H Z f g
 rw [show rho L x*t x*
    (pairA (warp L x) 1 (oneForm f x) (oneForm g x)*pairS b 2 W V+
    f x*g x*((mu:ℂ)^2*pairS b 2 W V))=
    pairS b 2 W V*(t x*(rho L x*pairA (warp L x) 1 (oneForm f x) (oneForm g x)+
      rho L x*(mu:ℂ)^2*f x*g x)) by ring,Q,
    selected_on_shell_vertex _ _ _ _ _ _ _ _ ht hf hg ht1 hf1 hg1 et ef eg]

#print axioms actual_external_gradient
#print axioms actual_metric_inverse
#print axioms actual_density_gradient
#print axioms true_physical_vertex_divergence
end AdS5CFT4.Protected.InternalG3Tau
