import AdS5CFT4.Gauge.STUGaugedPlasmaMatrix
/-! Actual field + fluid work and damping of the two dynamical
photons. No sign of the roots is taken from an assumed stability
criterion. The conserved quadratic energy of the e=0 pencil
is strictly positive, and the only negative power for e>0 is the
positive regular conductivity of the matter sector. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Complex Matrix Finset
open scoped BigOperators
def realForm(S:Sigma)(x:R2):ℝ:=∑i:Fin 2,∑j:Fin 2,x i*S i j*x j
def dissipation(S:Sigma)(F:C2):ℝ:=realForm S (fun i=>(F i).re)+realForm S (fun i=>(F i).im)
def normEnergy(w:ℝ)(v:ℂ)(F:C2):ℝ:=w*Complex.normSq v+Complex.normSq (F 0)+Complex.normSq (F 1)

theorem true_energy_work(S:Sigma)(n:R2)(w e:ℝ)(ell v:ℂ)(F:C2)
    (wp:0<w)(h:matrix S n w e ell *ᵥ packMode v F=0):
    ell.re*normEnergy w v F= -e*dissipation S F:=by
  obtain ⟨M,H⟩:=(actual_rows S n w e ell v F).mp h
  have M0:(w:ℂ)*ell*v=momentumForce n F:=by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr wp.ne')).mp at M
    linear_combination M
  have A:=congrArg (fun z:ℂ=>(star v*z).re) M0
  have B:=congrArg (fun z:ℂ=>(star (F 0)*z).re) (H 0)
  have C:=congrArg (fun z:ℂ=>(star (F 1)*z).re) (H 1)
  norm_num [momentumForce,applySigma,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.star_def] at A B C
  norm_num [normEnergy,dissipation,realForm,Fin.sum_univ_two,Complex.normSq_apply]
  linear_combination A+B+C

theorem energy_positive(w:ℝ)(wp:0<w)(v:ℂ)(F:C2)(N:packMode v F≠0):
    0<normEnergy w v F:=by
  unfold normEnergy
  have V:=mul_nonneg wp.le (Complex.normSq_nonneg v)
  have F0:=Complex.normSq_nonneg (F 0)
  have F1:=Complex.normSq_nonneg (F 1)
  by_contra! Z
  have hV:Complex.normSq v=0:=by nlinarith
  have hF0:Complex.normSq (F 0)=0:=by linarith
  have hF1:Complex.normSq (F 1)=0:=by linarith
  rw [Complex.normSq_eq_zero] at hV hF0 hF1
  apply N
  ext i;fin_cases i <;>simp [packMode,hV,hF0,hF1]

theorem dissipation_strict(S:Sigma)(F:C2)(H:∀x:R2,x≠0→0<realForm S x)(Fn:F≠0):
    0<dissipation S F:=by
  have nn(x:R2):0≤realForm S x:=by
    by_cases Z:x=0
    · subst x;simp [realForm]
    · exact (H x Z).le
  unfold dissipation
  by_cases R:(fun i=>(F i).re)=0
  · have I:(fun i=>(F i).im)≠0:=by
      intro I
      apply Fn
      funext i
      apply Complex.ext
      · exact congrFun R i
      · exact congrFun I i
    exact add_pos_of_nonneg_of_pos (nn _) (H _ I)
  · exact add_pos_of_pos_of_nonneg (H _ R) (nn _)

theorem true_plasma_strict_damping(S:Sigma)(n:R2)(w e:ℝ)(ell:ℂ)(wp:0<w)(ep:0<e)
    (np:n≠0)(pos:∀x:R2,x≠0→0<realForm S x)
    (P:polynomial S n w e ell=0):ell.re<0:=by
  obtain ⟨Z,Zn,Zeq⟩:=(measured_mode_iff S n w e ell).mp P
  let v:=Z 0
  let F:C2:=![Z 1,Z 2]
  have same:packMode v F=Z:=by ext i;fin_cases i <;>rfl
  rw [←same] at Zeq Zn
  have Fn:F≠0:=by
    intro Fz
    have H:∀i:Fin 2,ell*F i= -(n i:ℂ)*v-(e:ℂ)*applySigma S F i:=
      ((actual_rows S n w e ell v F).mp Zeq).2
    rw [Fz] at H
    have nz:∃i:Fin 2,n i≠0:=by
      by_contra! H;apply np;funext i;exact H i
    obtain ⟨i,ni⟩:=nz
    have A:=H i
    norm_num [applySigma] at A
    have v0:v=0:=A.resolve_left ni
    apply Zn
    ext j;fin_cases j <;>simp [packMode,v0,Fz]
  have W:=true_energy_work S n w e ell v F wp Zeq
  have Q:=energy_positive w wp v F Zn
  have D:=dissipation_strict S F pos Fn
  by_contra! I
  have T:=mul_nonneg I Q.le
  nlinarith

#print axioms true_energy_work
#print axioms true_plasma_strict_damping
end AdS5CFT4.Gauge.STUGaugedPlasma
