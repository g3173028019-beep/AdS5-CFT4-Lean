import AdS5CFT4.Protected.TenGreenWeightedSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact all-degree order-two Gegenbauer expansion of the localized
massless product-space Green kernel. The quartic kernel itself has
order four: keeping the order-two harmonics of S⁵ requires a nontrivial
radial weight, proved directly by absolutely convergent Cauchy products. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen
open Complex Finset
open AdS5CFT4.Moduli.Multipoles
open scoped BigOperators
def A(z:ℂ):ℂ:=1/(1-z)^2
def B(z:ℂ):ℂ:=(1+z)/(1-z)^3
def thirdValue (z:ℂ):ℂ:=(1+4*z+z^2)/(1-z)^4
def weighted (z w:ℂ)(n:ℕ):ℂ:=
  ∑ij∈Finset.antidiagonal n,
    ((1-z*w)*(indexPow 3 z ij.1*indexPow 1 w ij.2+
      2*(indexPow 2 z ij.1*indexPow 2 w ij.2)+indexPow 1 z ij.1*indexPow 3 w ij.2)+
    (1+z*w)*(indexPow 2 z ij.1*indexPow 1 w ij.2+indexPow 1 z ij.1*indexPow 2 w ij.2))
lemma weighted_coeff {z w b c:ℂ}(n:ℕ)(sm:z+w=2*b)(pr:z*w=c):
  weighted z w n=((n:ℂ)+2)*(((n:ℂ)+3)-((n:ℂ)+1)*c)*gegen n b c:=by
  unfold weighted
  rw [roots_G n b c z w sm pr,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  have E:ij.1+ij.2=n:=Finset.mem_antidiagonal.mp hij
  have F:(n:ℂ)=(ij.1:ℂ)+(ij.2:ℂ):=by exact_mod_cast E.symm
  rw [←pr,F]
  simp only [indexPow,Nat.cast_add,Nat.cast_one,pow_one]
  ring
lemma nonzero_den {z:ℂ}(h:‖z‖<1):1-z≠0:=by
  intro e;have E:z=1:=by linear_combination -e
  subst z;simp at h
lemma summed_weighted {z w:ℂ}(hz:‖z‖<1)(hw:‖w‖<1):
  HasSum (weighted z w) ((1-z*w)*(thirdValue z*A w+2*(B z*B w)+A z*thirdValue w)+
     (1+z*w)*(B z*A w+A z*B w)):=by
  have az:=has_one hz;have bz:=has_two hz;have cz:=has_three hz
  have aw:=has_one hw;have bw:=has_two hw;have cw:=has_three hw
  have ca:=cauchy cz aw cz.summable.norm aw.summable.norm
  have bb:=cauchy bz bw bz.summable.norm bw.summable.norm
  have ac:=cauchy az cw az.summable.norm cw.summable.norm
  have ba:=cauchy bz aw bz.summable.norm aw.summable.norm
  have ab:=cauchy az bw az.summable.norm bw.summable.norm
  have H:=((((ca.add (bb.mul_left 2)).add ac).mul_left (1-z*w)).add (((ba.add ab).mul_left (1+z*w))))
  convert H using 1
  · funext n
    simp only [weighted,convolution,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  · rfl
lemma weight_value {z w:ℂ}(hz:‖z‖<1)(hw:‖w‖<1):
  (1-z*w)*(thirdValue z*A w+2*(B z*B w)+A z*thirdValue w)+
     (1+z*w)*(B z*A w+A z*B w)=6*(1-z*w)^3/((1-z)*(1-w))^4:=by
  unfold A B thirdValue
  field_simp [nonzero_den hz,nonzero_den hw]
  ring
theorem roots_weighted {z w b c:ℂ}(hz:‖z‖<1)(hw:‖w‖<1)
    (sm:z+w=2*b)(pr:z*w=c):
   HasSum (fun n:ℕ=>((n:ℂ)+2)*(((n:ℂ)+3)-((n:ℂ)+1)*c)*gegen n b c)
     (6*(1-c)^3/(1-2*b+c)^4):=by
  have H:=summed_weighted hz hw
  rw [weight_value hz hw] at H
  have D:(1-z)*(1-w)=1-2*b+c:=by rw [←sm,←pr];ring
  rw [D,pr] at H
  convert H using 1;funext n; exact (weighted_coeff n sm pr).symm
/-- The true quartic denominator resolved into S⁵ Gegenbauer
harmonics, with every angular direction |t|≤1 and every 0<r<1.
Multiplying by powers of r and the physical source normalization is
performed separately, rather than reassigning the angular coefficients. -/
theorem angular_expansion {t r:ℝ}(ht:|t|≤1)(hr:0<r)(h1:r<1):
    HasSum (fun n:ℕ=>((n:ℂ)+2)*(((n:ℂ)+3)-((n:ℂ)+1)*(r:ℂ)^2)*
      gegen n (t:ℂ) 1*(r:ℂ)^n/(6*(1-(r:ℂ)^2)^3))
      (1/(1-2*(t:ℂ)*(r:ℂ)+(r:ℂ)^2)^4):=by
  let u:=phase t (1^2)
  obtain ⟨sm,pr,nr⟩:=phase_properties (show 0≤(1:ℝ) by norm_num) ht
  change u+star u=2*(t:ℂ) at sm
  have pr':u*star u=1:=by simpa [u] using pr
  have nr':‖u‖=1:=nr
  have hz:‖(r:ℂ)*u‖<1:=by simpa [norm_mul,nr',Real.norm_of_nonneg hr.le] using h1
  have hw:‖(r:ℂ)*star u‖<1:=by simpa [norm_mul,nr',Real.norm_of_nonneg hr.le] using h1
  have M:(r:ℂ)*u+(r:ℂ)*star u=2*((t:ℂ)*(r:ℂ)):=by linear_combination (r:ℂ)*sm
  have P:(r:ℂ)*u*((r:ℂ)*star u)=(r:ℂ)^2:=by linear_combination (r:ℂ)^2*pr'
  have H:=roots_weighted hz hw M P
  have D:1-(r:ℂ)^2≠0:=by
    exact_mod_cast (show (1:ℝ)-r^2≠0 by nlinarith)
  have e(n:ℕ):gegen n ((t:ℂ)*(r:ℂ)) ((r:ℂ)^2)=gegen n (t:ℂ) 1*(r:ℂ)^n:=by
    rw [roots_G n _ _ _ _ M P,roots_G n _ _ _ _ sm pr',Finset.sum_mul]
    apply Finset.sum_congr rfl;intro ij hij
    have E:ij.1+ij.2=n:=Finset.mem_antidiagonal.mp hij
    rw [←E,pow_add,mul_pow,mul_pow]
    ring
  have Q:=H.mul_right (1/(6*(1-(r:ℂ)^2)^3))
  convert Q using 1
  · funext n;rw [e];ring
  · field_simp [D]
theorem angular_absolute {t r:ℝ}(ht:|t|≤1)(hr:0<r)(h1:r<1):
    Summable (fun n:ℕ=>‖((n:ℂ)+2)*(((n:ℂ)+3)-((n:ℂ)+1)*(r:ℂ)^2)*
      gegen n (t:ℂ) 1*(r:ℂ)^n/(6*(1-(r:ℂ)^2)^3)‖):=
   (angular_expansion ht hr h1).summable.norm
#print axioms angular_expansion
#print axioms angular_absolute
end AdS5CFT4.Protected.TenGreen
