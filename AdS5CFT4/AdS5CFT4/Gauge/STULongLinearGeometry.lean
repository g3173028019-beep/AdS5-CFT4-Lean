import AdS5CFT4.Gauge.STULongDualMaxwell
/-! True 3D local linearized geometry at a Lorentzian normal event.
Supply actual first/second coordinate jets of the metric perturbation
and background second jet. The ordinary local inverse matrix is
differentiable (standard GL smoothness). Its derivative is recovered
from its true inverse identity instead of inserted as a fitted row. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Finset Filter Set
open scoped BigOperators Topology
abbrev Mat:=N→N→ℝ
abbrev J1:=N→N→N→ℝ
abbrev J2:=N→N→N→N→ℝ
def ηg(i j:N):ℝ:=η i*δ i j
def invVar(h:Mat)(i j:N):ℝ:= -η i*η j*h i j
theorem inverse_var(h:Mat)(I:ℝ→Mat)(ID:Mat)
    (I0:∀i j,I 0 i j=ηg i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (ID i j) 0)
    (inv:∀i j,(fun ε:ℝ=>∑k:N,(ηg i k+ε*h i k)*I ε k j)=ᶠ[𝓝 0](fun _=>δ i j)):
    ∀i j,ID i j=invVar h i j:=by
  intro i j
  have B(k:N):HasDerivAt (fun ε:ℝ=>(ηg i k+ε*h i k)*I ε k j)
      (h i k*ηg k j+ηg i k*ID k j) 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).mul_const (h i k)).const_add (ηg i k)).mul (IJ k j)).congr_deriv
    simp [I0] <;>ring
  have E:HasDerivAt (fun ε:ℝ=>∑k:N,(ηg i k+ε*h i k)*I ε k j)
      (∑k:N,(h i k*ηg k j+ηg i k*ID k j)) 0:=by
    exact HasDerivAt.fun_sum (fun k _=>B k)
  have Z:=E.unique ((hasDerivAt_const 0 (δ i j)).congr_of_eventuallyEq (inv i j))
  fin_cases i <;>fin_cases j <;>norm_num [ηg,η,δ,invVar,Fin.sum_univ_three] at Z ⊢ <;>linarith
def christoffel(I:Mat)(d:J1)(i j k:N):ℝ:=
  (∑l:N,I i l*(d j l k+d k l j-d l j k))/2
def secondChristoffel(I:Mat)(d:J1)(dd:J2)(a i j k:N):ℝ:=
  (∑l:N,((-∑p:N,∑q:N,I i p*d a p q*I q l)*(d j l k+d k l j-d l j k)+
    I i l*(dd a j l k+dd a k l j-dd a l j k)))/2
def linearD (h:Mat)(G H:J2)(a i j k:N):ℝ:=
  (∑l:N,(invVar h i l*(G a j l k+G a k l j-G a l j k)+
    ηg i l*(H a j l k+H a k l j-H a l j k)))/2
theorem Γ_zero(I0:Mat)(i j k:N):christoffel I0 0 i j k=0:=by
  simp [christoffel,Fin.sum_univ_three]
theorem actual_second_jet(I:ℝ→Mat)(h:Mat)(d:J1)(G H:J2)(a i j k:N)
    (I0:∀i j,I 0 i j=ηg i j)
    (IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (invVar h i j) 0):
    HasDerivAt (fun ε:ℝ=>secondChristoffel (I ε) (fun a b c=>ε*d a b c)
      (fun a b c f=>G a b c f+ε*H a b c f) a i j k)
      (linearD h G H a i j k) 0:=by
  -- derivative of coordinate inverse (its background value vanishes).
  have A(l:N)(p q:N):HasDerivAt (fun ε:ℝ=>I ε i p*(ε*d a p q)*I ε q l)
      (ηg i p*d a p q*ηg q l) 0:=by
    apply (((IJ i p).mul ((hasDerivAt_id' (0:ℝ)).mul_const (d a p q))).mul (IJ q l)).congr_deriv
    simp [I0] <;>ring
  have D(l:N)(p:N): HasDerivAt (fun ε:ℝ=>∑q:N,I ε i p*(ε*d a p q)*I ε q l)
       (∑q:N,ηg i p*d a p q*ηg q l) 0:=by
    exact HasDerivAt.fun_sum (fun q _=>A l p q)
  have DD(l:N):HasDerivAt (fun ε:ℝ=> -∑p:N,∑q:N,I ε i p*(ε*d a p q)*I ε q l)
      (-(∑p:N,∑q:N,ηg i p*d a p q*ηg q l)) 0:=by
    have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun p _=>D l p)
    convert E.neg using 1
  have C (l:N):HasDerivAt (fun ε:ℝ=>ε*d j l k+ε*d k l j-ε*d l j k)
      (d j l k+d k l j-d l j k) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).mul_const (d j l k)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (d k l j))).sub
      ((hasDerivAt_id' (0:ℝ)).mul_const (d l j k))) using 1
    simp
  have P(l:N):HasDerivAt (fun ε:ℝ=>(-∑p:N,∑q:N,I ε i p*(ε*d a p q)*I ε q l)*
      (ε*d j l k+ε*d k l j-ε*d l j k)) 0 0:=by
    apply ((DD l).mul (C l)).congr_deriv;simp [Fin.sum_univ_three]
  have Q(l:N):HasDerivAt (fun ε:ℝ=>I ε i l*
      ((G a j l k+ε*H a j l k)+(G a k l j+ε*H a k l j)-(G a l j k+ε*H a l j k)))
      (invVar h i l*(G a j l k+G a k l j-G a l j k)+ηg i l*(H a j l k+H a k l j-H a l j k)) 0:=by
    have V:=((((hasDerivAt_id' (0:ℝ)).mul_const (H a j l k)).const_add (G a j l k)).add
      (((hasDerivAt_id' (0:ℝ)).mul_const (H a k l j)).const_add (G a k l j))).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const (H a l j k)).const_add (G a l j k))
    apply ((IJ i l).mul V).congr_deriv
    simp [I0] <;>ring
  unfold secondChristoffel linearD
  have E:=HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>(P l).add (Q l))
  convert E.div_const 2 using 1
  simp
def ric3(I:Mat)(d:J1)(dd:J2)(j k:N):ℝ:=
    (∑i:N,(secondChristoffel I d dd i i j k-secondChristoffel I d dd k i j i))+
      (∑i:N,∑l:N,(christoffel I d i i l*christoffel I d l j k-
        christoffel I d i k l*christoffel I d l j i))
def linearRic(h:Mat)(G H:J2)(j k:N):ℝ:=
    ∑i:N,(linearD h G H i i j k-linearD h G H k i j i)
theorem actual_christoffel_jet(I:ℝ→Mat)(h:Mat)(d:J1)(i j k:N)
    (I0:∀i j,I 0 i j=ηg i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (invVar h i j) 0):
    HasDerivAt (fun ε=>christoffel (I ε) (fun a b c=>ε*d a b c) i j k)
      (christoffel ηg d i j k) 0:=by
  have D(l:N):HasDerivAt (fun ε:ℝ=>I ε i l*(ε*d j l k+ε*d k l j-ε*d l j k))
      (ηg i l*(d j l k+d k l j-d l j k)) 0:=by
    have E:=((((hasDerivAt_id' (0:ℝ)).mul_const (d j l k)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (d k l j))).sub ((hasDerivAt_id' (0:ℝ)).mul_const (d l j k)))
    apply ((IJ i l).mul E).congr_deriv
    simp [I0]
  unfold christoffel
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>D l)).div_const 2
theorem actual_linear_Ricci(I:ℝ→Mat)(h:Mat)(d:J1)(G H:J2)(j k:N)
    (I0:∀i j,I 0 i j=ηg i j)(IJ:∀i j,HasDerivAt (fun ε=>I ε i j) (invVar h i j) 0):
    HasDerivAt (fun ε:ℝ=>ric3 (I ε) (fun a b c=>ε*d a b c)
      (fun a b c e=>G a b c e+ε*H a b c e) j k) (linearRic h G H j k) 0:=by
  have D(i:N):HasDerivAt (fun ε:ℝ=>secondChristoffel (I ε) (fun a b c=>ε*d a b c)
      (fun a b c e=>G a b c e+ε*H a b c e) i i j k-
      secondChristoffel (I ε) (fun a b c=>ε*d a b c)
      (fun a b c e=>G a b c e+ε*H a b c e) k i j i)
      (linearD h G H i i j k-linearD h G H k i j i) 0:=
    (actual_second_jet I h d G H i i j k I0 IJ).sub (actual_second_jet I h d G H k i j i I0 IJ)
  have Γ0(i j k:N):christoffel (I 0) (fun a b c=>(0:ℝ)*d a b c) i j k=0:=by
    simp [christoffel,Fin.sum_univ_three]
  have C (i l:N):HasDerivAt (fun ε:ℝ=>
      christoffel (I ε) (fun a b c=>ε*d a b c) i i l*christoffel (I ε) (fun a b c=>ε*d a b c) l j k-
      christoffel (I ε) (fun a b c=>ε*d a b c) i k l*christoffel (I ε) (fun a b c=>ε*d a b c) l j i) 0 0:=by
    apply (((actual_christoffel_jet I h d i i l I0 IJ).mul (actual_christoffel_jet I h d l j k I0 IJ)).sub
      ((actual_christoffel_jet I h d i k l I0 IJ).mul (actual_christoffel_jet I h d l j i I0 IJ))).congr_deriv
    simp [christoffel]
  have X0 (i:N):HasDerivAt (fun ε:ℝ=>∑l:N,
      (christoffel (I ε) (fun a b c=>ε*d a b c) i i l*christoffel (I ε) (fun a b c=>ε*d a b c) l j k-
      christoffel (I ε) (fun a b c=>ε*d a b c) i k l*christoffel (I ε) (fun a b c=>ε*d a b c) l j i)) 0 0:=by
    simpa using HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>C i l)
  unfold ric3 linearRic
  have K:=(HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>D i)).add (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>X0 i))
  convert K using 1
  simp
#print axioms actual_linear_Ricci
#print axioms inverse_var
#print axioms actual_second_jet
end AdS5CFT4.Gauge.STULongDual
