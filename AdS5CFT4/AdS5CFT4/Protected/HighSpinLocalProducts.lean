import AdS5CFT4.Protected.HighSpinActualJets

/-! Exact local free scalar bilinear polarization jets, on the
actual smooth spacetime ring. Both polarization derivatives and
spacetime derivatives use independent, genuine coordinate maps.
The on-shell divergence of a single homogeneous product is then
k² times one cross row plus l² times the other in d=4. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset
open scoped BigOperators
def product(z:D→ℂ)(k l:ℕ)(f g:F):F:=jet z k f*jet z l g
def cross(z:D→ℂ)(k l:ℕ)(f g:F):F:=∑a:D,product z k l (d a f) (d a g)
def pfirst(z:D→ℂ)(k l:ℕ)(f g:F)(a:D):F:=
    (k:ℂ) • product z (k-1) l (d a f) g+(l:ℂ) • product z k (l-1) f (d a g)
def psecond(z:D→ℂ)(k l:ℕ)(f g:F)(a:D):F:=
    (k:ℂ) • pfirst z (k-1) l (d a f) g a+(l:ℂ) • pfirst z k (l-1) f (d a g) a
lemma product_jet_deriv(z:D→ℂ)(k l:ℕ)(f g:F)(a:D)(x:Point):
    HasDerivAt (fun t:ℝ=>evaluate x (product (pstep z a t) k l f g)) (evaluate x (pfirst z k l f g a)) 0:=by
  have H:=(jet_polar_derivative z a k f x).fun_mul (jet_polar_derivative z a l g x)
  convert H using 1
  · funext t;rfl
  · simp only [pstep_zero,pfirst,product,map_add,map_smul,smul_eq_mul]
    simp only [show ∀p q:F,evaluate x (p*q)=evaluate x p*evaluate x q from fun p q=>rfl]
    ring
lemma first_jet_deriv(z:D→ℂ)(k l:ℕ)(f g:F)(a:D)(x:Point):
    HasDerivAt (fun t:ℝ=>evaluate x (pfirst (pstep z a t) k l f g a)) (evaluate x (psecond z k l f g a)) 0:=by
  have H:=((product_jet_deriv z (k-1) l (d a f) g a x).const_mul (k:ℂ)).fun_add
      ((product_jet_deriv z k (l-1) f (d a g) a x).const_mul (l:ℂ))
  simpa only [pfirst,psecond,map_add,map_smul,smul_eq_mul,Pi.add_apply] using H
lemma product_d(z:D→ℂ)(k l:ℕ)(f g:F)(a:D):
    d a (product z k l f g)=product z k l (d a f) g+product z k l f (d a g):=by
  unfold product;rw [d_mul,d_jet,d_jet]
lemma zero_left_product(z:D→ℂ)(k l:ℕ)(g:F):product z k l 0 g=0:=by simp [product,jet]
lemma zero_right_product(z:D→ℂ)(k l:ℕ)(f:F):product z k l f 0=0:=by simp [product,jet]
lemma sum_product_left(z:D→ℂ)(k l:ℕ)(f:D→F)(g:F):
    (∑a:D,product z k l (f a) g)=product z k l (∑a:D,f a) g:=by
  simp_rw [product,jet,map_sum,sum_mul]
lemma sum_product_right(z:D→ℂ)(k l:ℕ)(f:F)(g:D→F):
    (∑a:D,product z k l f (g a))=product z k l f (∑a:D,g a):=by
  simp_rw [product,jet,map_sum,mul_sum]
lemma div_first(z:D→ℂ)(k l:ℕ)(f g:F)(hf:wave f=0)(hg:wave g=0):
    (∑a:D,d a (pfirst z k l f g a))=(k:ℂ) • cross z (k-1) l f g+(l:ℂ) • cross z k (l-1) f g:=by
  unfold pfirst
  simp_rw [map_add,map_smul,product_d,smul_add,sum_add_distrib,←smul_sum]
  rw [sum_product_left,sum_product_right]
  change (k:ℂ) • product z (k-1) l (wave f) g+(k:ℂ) • cross z (k-1) l f g+
      ((l:ℂ) • cross z k (l-1) f g+(l:ℂ) • product z k (l-1) f (wave g))=_
  rw [hf,hg,zero_left_product,zero_right_product,smul_zero,smul_zero,zero_add,add_zero]
lemma lap_second(z:D→ℂ)(k l:ℕ)(f g:F)(hf:wave f=0)(hg:wave g=0):
    (∑a:D,psecond z k l f g a)=(2*(k:ℂ)*(l:ℂ)) • cross z (k-1) (l-1) f g:=by
  unfold psecond pfirst
  simp_rw [smul_add,smul_smul,sum_add_distrib,←smul_sum]
  rw [sum_product_left,sum_product_right]
  change ((k:ℂ)*((k-1:ℕ):ℂ)) • product z (k-1-1) l (wave f) g+
      ((k:ℂ)*(l:ℂ)) • cross z (k-1) (l-1) f g+
      (((l:ℂ)*(k:ℂ)) • cross z (k-1) (l-1) f g+((l:ℂ)*((l-1:ℕ):ℂ)) • product z k (l-1-1) f (wave g))=_
  rw [hf,hg,zero_left_product,zero_right_product,smul_zero,smul_zero,zero_add,add_zero]
  module
lemma along_cross(z:D→ℂ)(k l:ℕ)(f g:F):along z (cross z k l f g)=cross z (k+1) l f g+cross z k (l+1) f g:=by
  unfold cross product
  simp_rw [map_sum,along_product,←jet_succ,sum_add_distrib]
def thomasProduct(z:D→ℂ)(k l:ℕ)(f g:F):F:=
    ((k+l:ℕ):ℂ) • (∑a:D,d a (pfirst z k l f g a))-
    (1/2:ℂ) • along z (∑a:D,psecond z k l f g a)
/-- Four-dimensional Thomas derivative (s ∂_z − z Δ_z/2) divergence
on the true massless scalar product of degree s=k+l. This is a
local identity for arbitrary actual smooth wave solutions. -/
theorem thomas_product_actual(z:D→ℂ)(k l:ℕ)(f g:F)(hf:wave f=0)(hg:wave g=0):
    thomasProduct z k l f g=(k:ℂ)^2 • cross z (k-1) l f g+(l:ℂ)^2 • cross z k (l-1) f g:=by
  unfold thomasProduct
  rw [div_first z k l f g hf hg,lap_second z k l f g hf hg,map_smul,along_cross]
  cases k <;>cases l <;>simp only [Nat.zero_add,Nat.add_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_succ,Nat.zero_sub,Nat.succ_sub_one,
      zero_mul,mul_zero,zero_smul,zero_add,add_zero,smul_zero,sub_zero,zero_pow (by decide:(2:ℕ)≠0),smul_add,smul_smul] <;>module
#print axioms product_jet_deriv
#print axioms first_jet_deriv
#print axioms thomas_product_actual
end AdS5CFT4.Protected.HighSpin
