import AdS5CFT4.Perturbative.TorusC111Gradient
/-! Actual second product differentiation with explicit germs,
then the momentum-conserving three-edge hyperbolic Laplacian. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex Filter
open scoped Topology UpperHalfPlane

theorem second_prod3(f g h df dg dh:ℝ→ℝ)(x ddf ddg ddh:ℝ)
    (F:∀ᶠ t in 𝓝 x,HasDerivAt f (df t) t)
    (G:∀ᶠ t in 𝓝 x,HasDerivAt g (dg t) t)
    (H:∀ᶠ t in 𝓝 x,HasDerivAt h (dh t) t)
    (DF:HasDerivAt df ddf x)(DG:HasDerivAt dg ddg x)(DH:HasDerivAt dh ddh x):
    deriv (deriv (fun t=>f t*g t*h t)) x=
      ddf*g x*h x+f x*ddg*h x+f x*g x*ddh+
      2*(df x*dg x*h x+df x*g x*dh x+f x*dg x*dh x):=by
  have E:deriv (fun t=>f t*g t*h t)=ᶠ[𝓝 x]
      fun t=>df t*g t*h t+f t*dg t*h t+f t*g t*dh t:=by
    filter_upwards [F,G,H] with t hf hg hh
    have D:=((hf.mul hg).mul hh).deriv
    change deriv (fun t=>f t*g t*h t) t=_ at D
    rw [D]
    simp only [Pi.mul_apply]
    ring
  rw [E.deriv_eq]
  have fx:=F.self_of_nhds
  have gx:=G.self_of_nhds
  have hx:=H.self_of_nhds
  have D:=(((DF.mul gx).mul hx).add ((fx.mul DG).mul hx)).add ((fx.mul gx).mul DH)
  convert D.deriv using 1 <;> simp only [Pi.mul_apply,Pi.add_apply] <;> ring

def thirdLabel(p q:Labels):Labels:= -(p+q)

def regularPair(p q:Labels):Prop:=p≠0∧q≠0∧thirdLabel p q≠0

def tripleXY(p q:Labels)(x y:ℝ):ℝ:=by
  classical
  exact if regularPair p q then labelCoeff p x y*labelCoeff q x y*labelCoeff (thirdLabel p q) x y else 0

def hyperLaplacian(f:ℝ→ℝ→ℝ)(x y:ℝ):ℝ:=
  y^2*(deriv (deriv fun t=>f t y) x+deriv (deriv fun t=>f x t) y)

theorem regular_triple_x(z:ℍ)(p q:Labels)(R:regularPair p q):
    deriv (deriv fun x=>tripleXY p q x z.im) z.re=
      coeffXX (p 0) (p 1) z.re z.im*labelCoeff q z.re z.im*
        labelCoeff (thirdLabel p q) z.re z.im+
      labelCoeff p z.re z.im*coeffXX (q 0) (q 1) z.re z.im*
        labelCoeff (thirdLabel p q) z.re z.im+
      labelCoeff p z.re z.im*labelCoeff q z.re z.im*
        coeffXX (thirdLabel p q 0) (thirdLabel p q 1) z.re z.im+
      2*(labelCoeffX p z.re z.im*labelCoeffX q z.re z.im*labelCoeff (thirdLabel p q) z.re z.im+
        labelCoeffX p z.re z.im*labelCoeff q z.re z.im*labelCoeffX (thirdLabel p q) z.re z.im+
        labelCoeff p z.re z.im*labelCoeffX q z.re z.im*labelCoeffX (thirdLabel p q) z.re z.im):=by
  simp only [tripleXY,if_pos R]
  have A(k:Labels)(hk:k≠0):∀ᶠ t in 𝓝 z.re,
      HasDerivAt (fun x=>labelCoeff k x z.im) (labelCoeffX k t z.im) t:=by
    filter_upwards [(realD_cont_x (k 0) (k 1) z.im).continuousAt.eventually_ne (realD_ne z k hk)] with t ht
    exact coeff_dx (k 0) (k 1) t z.im ht
  exact second_prod3 (fun x=>labelCoeff p x z.im) (fun x=>labelCoeff q x z.im)
    (fun x=>labelCoeff (thirdLabel p q) x z.im) (fun x=>labelCoeffX p x z.im)
    (fun x=>labelCoeffX q x z.im) (fun x=>labelCoeffX (thirdLabel p q) x z.im)
    z.re _ _ _ (A p R.1) (A q R.2.1) (A _ R.2.2)
    (coeffX_dx _ _ _ _ (realD_ne z p R.1)) (coeffX_dx _ _ _ _ (realD_ne z q R.2.1))
    (coeffX_dx _ _ _ _ (realD_ne z _ R.2.2))

theorem regular_triple_y(z:ℍ)(p q:Labels)(R:regularPair p q):
    deriv (deriv fun y=>tripleXY p q z.re y) z.im=
      coeffYY (p 0) (p 1) z.re z.im*labelCoeff q z.re z.im*
        labelCoeff (thirdLabel p q) z.re z.im+
      labelCoeff p z.re z.im*coeffYY (q 0) (q 1) z.re z.im*
        labelCoeff (thirdLabel p q) z.re z.im+
      labelCoeff p z.re z.im*labelCoeff q z.re z.im*
        coeffYY (thirdLabel p q 0) (thirdLabel p q 1) z.re z.im+
      2*(labelCoeffY p z.re z.im*labelCoeffY q z.re z.im*labelCoeff (thirdLabel p q) z.re z.im+
        labelCoeffY p z.re z.im*labelCoeff q z.re z.im*labelCoeffY (thirdLabel p q) z.re z.im+
        labelCoeff p z.re z.im*labelCoeffY q z.re z.im*labelCoeffY (thirdLabel p q) z.re z.im):=by
  simp only [tripleXY,if_pos R]
  have A(k:Labels)(hk:k≠0):∀ᶠ t in 𝓝 z.im,
      HasDerivAt (fun y=>labelCoeff k z.re y) (labelCoeffY k z.re t) t:=by
    filter_upwards [(realD_cont_y (k 0) (k 1) z.re).continuousAt.eventually_ne (realD_ne z k hk)] with t ht
    exact coeff_dy (k 0) (k 1) z.re t ht
  exact second_prod3 (fun y=>labelCoeff p z.re y) (fun y=>labelCoeff q z.re y)
    (fun y=>labelCoeff (thirdLabel p q) z.re y) (fun y=>labelCoeffY p z.re y)
    (fun y=>labelCoeffY q z.re y) (fun y=>labelCoeffY (thirdLabel p q) z.re y)
    z.im _ _ _ (A p R.1) (A q R.2.1) (A _ R.2.2)
    (coeffY_dy _ _ _ _ (realD_ne z p R.1)) (coeffY_dy _ _ _ _ (realD_ne z q R.2.1))
    (coeffY_dy _ _ _ _ (realD_ne z _ R.2.2))

theorem regular_triple_laplace(z:ℍ)(p q:Labels)(R:regularPair p q):
    hyperLaplacian (tripleXY p q) z.re z.im=2*(lapsePair z p q (thirdLabel p q)+
      lapsePair z q (thirdLabel p q) p+lapsePair z (thirdLabel p q) p q):=by
  rw [hyperLaplacian,regular_triple_x z p q R,regular_triple_y z p q R]
  unfold lapsePair
  have P:=coeff_harmonic _ _ _ _ (realD_ne z p R.1)
  have Q:=coeff_harmonic _ _ _ _ (realD_ne z q R.2.1)
  have S:=coeff_harmonic _ _ _ _ (realD_ne z _ R.2.2)
  rw [show coeffYY (p 0) (p 1) z.re z.im= -coeffXX (p 0) (p 1) z.re z.im by linarith]
  rw [show coeffYY (q 0) (q 1) z.re z.im= -coeffXX (q 0) (q 1) z.re z.im by linarith]
  rw [show coeffYY (thirdLabel p q 0) (thirdLabel p q 1) z.re z.im=
    -coeffXX (thirdLabel p q 0) (thirdLabel p q 1) z.re z.im by linarith]
  ring

#print axioms regular_triple_laplace
end AdS5CFT4.Perturbative.Torus
