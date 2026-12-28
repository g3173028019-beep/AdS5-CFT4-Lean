import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! Actual analytic chart derivatives for the (1,1) superdescendant.
In the restricted odd cell the two active even coordinates are a
spacetime and a harmonic-matrix entry, with affine determinants.
All derivatives below are actual holomorphic derivatives, not formal
differentiations of a proposed OPE coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Filter
open scoped Topology
def Xpart(p:ℕ)(a t:ℂ):ℂ:=((1+a*t)⁻¹)^p
def Ypart(p:ℕ)(b s:ℂ):ℂ:=(1+b*s)^p
@[simp] theorem Xzero(p:ℕ)(a:ℂ):Xpart p a 0=1:=by simp [Xpart]
@[simp] theorem Yzero(p:ℕ)(b:ℂ):Ypart p b 0=1:=by simp [Ypart]
lemma Yderiv(p:ℕ)(b s:ℂ):
 HasDerivAt (Ypart p b) ((p:ℂ)*b*(1+b*s)^(p-1)) s:=by
 have H:=(((hasDerivAt_id' s).const_mul b).const_add 1).pow p
 convert H using 1 <;> first | rfl | ring
lemma Yfirst(p:ℕ)(b:ℂ):deriv (Ypart p b) 0=(p:ℂ)*b:=by
 rw [(Yderiv p b 0).deriv];simp
lemma Ysecond{p:ℕ}(hp:0<p)(b:ℂ):
 deriv (deriv (Ypart p b)) 0=(p:ℂ)*((p:ℂ)-1)*b^2:=by
 have F:deriv (Ypart p b)=fun s=>((p:ℂ)*b)*(1+b*s)^(p-1):=funext fun s=>(Yderiv p b s).deriv
 rw [F]
 have H:=((((hasDerivAt_id' (0:ℂ)).const_mul b).const_add 1).pow (p-1)).const_mul ((p:ℂ)*b)
 have e:(fun s=>((p:ℂ)*b)*(1+b*s)^(p-1))=
   (fun s=>((p:ℂ)*b)*(((fun x:ℂ=>1+b*x)^(p-1)) s)):=by funext; rfl
 rw [e,H.deriv]
 simp only [zero_mul,add_zero,one_pow,mul_one,Nat.cast_sub hp]
 norm_num;ring
lemma Xderiv(p:ℕ)(a:ℂ){t:ℂ}(ht:1+a*t≠0):
 HasDerivAt (Xpart p a) (-(p:ℂ)*a*Xpart (p+1) a t) t:=by
 have H:=((((hasDerivAt_id' t).const_mul a).const_add 1).inv ht).pow p
 convert H using 1
 · funext s;rfl
 · unfold Xpart
   cases p with
   | zero=>simp
   | succ p=>
      simp only [Nat.succ_sub_one,Nat.cast_succ,Pi.inv_apply]
      rw [show p+1+1=p+2 by omega,pow_add]
      field_simp [ht] <;>ring
lemma Xfirst(p:ℕ)(a:ℂ):deriv (Xpart p a) 0=-(p:ℂ)*a:=by
 rw [(Xderiv p a (t:=0) (by simp)).deriv,Xzero];ring
lemma Xsecond(p:ℕ)(a:ℂ):
 deriv (deriv (Xpart p a)) 0=(p:ℂ)*((p:ℂ)+1)*a^2:=by
 have ev:∀ᶠ t:ℂ in 𝓝 0,1+a*t≠0:=
   (by fun_prop:ContinuousAt (fun t:ℂ=>1+a*t) 0).eventually_ne (by simp)
 have H:(deriv (Xpart p a))=ᶠ[𝓝 0] fun t=>-(p:ℂ)*a*Xpart (p+1) a t:=
   ev.mono fun t ht=>(Xderiv p a ht).deriv
 rw [H.deriv_eq]
 have D:=((Xderiv (p+1) a (t:=0) (by simp)).const_mul (-(p:ℂ)*a)).deriv
 rw [D,Xzero]
 push_cast;ring
def boson(m n:ℕ)(a₁ b₁ a₂ b₂ t s:ℂ):ℂ:=
 (Xpart m a₁ t*Xpart n a₂ t)*(Ypart m b₁ s*Ypart n b₂ s)
theorem actual_mixed_derivative(m n:ℕ)(a₁ b₁ a₂ b₂:ℂ):
 deriv (fun t=>deriv (fun s=>boson m n a₁ b₁ a₂ b₂ t s) 0) 0=
 -((m:ℂ)*a₁+(n:ℂ)*a₂)*((m:ℂ)*b₁+(n:ℂ)*b₂):=by
 have e(t:ℂ):deriv (fun s=>boson m n a₁ b₁ a₂ b₂ t s) 0=
   (Xpart m a₁ t*Xpart n a₂ t)*((m:ℂ)*b₁+(n:ℂ)*b₂):=by
   have Y:=(((Yderiv m b₁ 0).mul (Yderiv n b₂ 0)).const_mul (Xpart m a₁ t*Xpart n a₂ t)).deriv
   unfold boson
   convert Y using 1 <;> simp [Pi.mul_apply]
 simp_rw [e]
 have X:=(((Xderiv m a₁ (t:=0) (by simp)).mul (Xderiv n a₂ (t:=0) (by simp))).mul_const ((m:ℂ)*b₁+(n:ℂ)*b₂)).deriv
 have F:(fun t=>Xpart m a₁ t*Xpart n a₂ t*((m:ℂ)*b₁+(n:ℂ)*b₂))=(fun t=>(Xpart m a₁*Xpart n a₂) t*((m:ℂ)*b₁+(n:ℂ)*b₂)):=by funext t;rfl
 rw [F,X];simp only [Xzero,mul_one,one_mul];ring
/-- Raw coefficient is the independently measured two-odd component of the
analytic-superfield propagator. The derivative subtraction is fixed by
requiring zero overlap of the projected vector with the scalar bottom. -/
def raw(m n:ℕ)(a₁ b₁ a₂ b₂:ℂ):ℂ:=(m:ℂ)*a₁*b₁+(n:ℂ)*a₂*b₂
def primary(m n:ℕ)(a₁ b₁ a₂ b₂:ℂ):ℂ:=
 raw m n a₁ b₁ a₂ b₂+
 (deriv (fun t=>deriv (fun s=>boson m n a₁ b₁ a₂ b₂ t s) 0) 0)/((m:ℂ)+n)
theorem primary_orthogonal(p:ℕ)(hp:0<p)(a b:ℂ):primary p 0 a b 0 0=0:=by
 unfold primary raw;rw [actual_mixed_derivative]
 have P:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
 norm_num;field_simp [P] <;>ring
theorem primary_difference{m n:ℕ}(h:0<m+n)(a₁ b₁ a₂ b₂:ℂ):
 primary m n a₁ b₁ a₂ b₂=(m:ℂ)*n/((m:ℂ)+n)*(a₁-a₂)*(b₁-b₂):=by
 unfold primary raw;rw [actual_mixed_derivative]
 have P:(m:ℂ)+n≠0:=by exact_mod_cast h.ne'
 field_simp [P] <;>ring
def raw2(p:ℕ)(a b t s:ℂ):ℂ:=(p:ℂ)*a*b*Xpart (p+1) a t*Ypart (p-1) b s
lemma raw_mixed{p:ℕ}(hp:0<p)(a b:ℂ):
 deriv (fun t=>deriv (fun s=>raw2 p a b t s) 0) 0=
 -(p:ℂ)*((p:ℂ)+1)*((p:ℂ)-1)*a^2*b^2:=by
 have E(t:ℂ):deriv (fun s=>raw2 p a b t s) 0=
   (p:ℂ)*a*b*Xpart (p+1) a t*((p:ℂ)-1)*b:=by
   unfold raw2
   rw [deriv_const_mul_field, Yfirst,Nat.cast_sub hp]
   norm_num;ring
 simp_rw [E]
 have H:=((((Xderiv (p+1) a (t:=0) (by simp)).const_mul ((p:ℂ)*a*b)).mul_const ((p:ℂ)-1)).mul_const b).deriv
 convert H using 1 <;> simp <;>push_cast <;>ring
def projectedNorm(p:ℕ)(a b:ℂ):ℂ:=(2/(p:ℂ))*
 (deriv (fun t=>deriv (fun s=>raw2 p a b t s) 0) 0)+
 ((p:ℂ)^2)⁻¹*(deriv (deriv (Xpart p a)) 0*deriv (deriv (Ypart p b)) 0)
theorem projected_norm{p:ℕ}(hp:0<p)(a b:ℂ):
 projectedNorm p a b=-((p:ℂ)^2-1)*a^2*b^2:=by
 unfold projectedNorm;rw [raw_mixed hp,Xsecond,Ysecond hp]
 have P:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
 field_simp [P] <;>ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.primary_difference
#print axioms AdS5CFT4.Protected.Analytic.projected_norm
