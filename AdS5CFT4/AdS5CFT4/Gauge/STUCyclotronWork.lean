import AdS5CFT4.Gauge.STUCyclotronResponse
/-! Actual electromagnetic work and spectral positivity of the
weak-field homogeneous hydrodynamic response. The magnetic
force does no local rest-frame work. The dissipative form is
the previously physical symmetric real incoherent conductivity.
No positivity of an arbitrary complex response is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCyclotron
open Complex Matrix Finset
open scoped BigOperators

def work(E J:ZVec):ℝ:=∑i:Fin 3,(star (E i)*J i).re
def realWork(S:Conductivity)(x:RVec):ℝ:=∑i:Fin 3,∑j:Fin 3,x i*S i j*x j

theorem actual_force_power(E J:ZVec)(n B:RVec)(w:ℝ)(s v:ℂ)
    (row:(w:ℂ)*s*v=allForce E J B n):
    (star v*allForce E J B n).re=w*s.re*Complex.normSq v:=by
  rw [←row]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.normSq_apply]
  ring

theorem work_force_split(E J:ZVec)(n B:RVec)(v:ℂ):
    work E J=work (electEff E B v) J+(star v*allForce E J B n).re-
      work (electEff E B v) (fun i=>(n i:ℂ)*v):=by
  rw [actual_total_force]
  norm_num [work,electEff,dot,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.star_def]
  ring

theorem work_constitutive_split(S:Conductivity)(n B:RVec)(E:ZVec)(v:ℂ):
    work (electEff E B v) (constitutive S n B E v)=
      work (electEff E B v) (fun i=>(n i:ℂ)*v)+work (electEff E B v) (cApply S (electEff E B v)):=by
  unfold work constitutive
  norm_num [Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem true_positive_work(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s v:ℂ)
    (row:(w:ℂ)*s*v=allForce E (constitutive S n B E v) B n):
    work E (constitutive S n B E v)=w*s.re*Complex.normSq v+
      work (electEff E B v) (cApply S (electEff E B v)):=by
  have H:=work_force_split E (constitutive S n B E v) n B v
  rw [actual_force_power E (constitutive S n B E v) n B w s v row,work_constitutive_split] at H
  linarith

theorem actual_complex_dissipation(S:Conductivity)(E:ZVec):
    work E (cApply S E)=realWork S (fun i=>(E i).re)+realWork S (fun i=>(E i).im):=by
  norm_num [work,cApply,realWork,Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.star_def]
  ring
theorem response_passive(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)(s:ℂ)
    (sym:∀i j,S i j=S j i)(wp:0<w)(D:0<damping S B)(sr:0≤s.re)
    (pos:∀x:RVec,0≤realWork S x):
    0≤work E (constitutive S n B E (velocity S n B E w s)):=by
  have denPositive:=denominator_positive_real S n B w s wp D sr
  have denN:denominator S n B w s≠0:=by
    intro Z;rw [Z,Complex.zero_re] at denPositive;exact (lt_irrefl 0) denPositive
  have row:=(actual_response_unique S n B E w s (velocity S n B E w s) sym denN).mpr rfl
  rw [true_positive_work S n B E w s _ row,actual_complex_dissipation]
  exact add_nonneg (mul_nonneg (mul_nonneg wp.le sr) (Complex.normSq_nonneg _)) (add_nonneg (pos _) (pos _))

theorem net_Hall_constraint(S:Conductivity)(n B:RVec)(E:ZVec)(w:ℝ)
    (sym:∀i j,S i j=S j i)(D0:denominator S n B w 0≠0):
    dot B (constitutive S n B E (velocity S n B E w 0))= -Complex.I*dot n E:=by
  have R:=(actual_response_unique S n B E w 0 (velocity S n B E w 0) sym D0).mpr rfl
  rw [actual_total_force] at R
  simp only [mul_zero,zero_mul] at R
  have H:=congrArg (fun z:ℂ=> -Complex.I*z) R
  linear_combination H+dot B (constitutive S n B E (velocity S n B E w 0))*Complex.I_sq

#print axioms true_positive_work
#print axioms actual_complex_dissipation
#print axioms response_passive
#print axioms net_Hall_constraint
end AdS5CFT4.Gauge.STUCyclotron
