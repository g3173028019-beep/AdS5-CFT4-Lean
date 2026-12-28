import AdS5CFT4.Perturbative.DefectTwoMagnonK2

/-! Tree-level normalized one-point function. The independently computed
true periodic site norm removes the arbitrary coordinate-wave phase.
The conversion to unit CFT two-point normalization is the planar
physical free-propagator/cyclic convention of 1506.06958 Eq. (2.21);
the modulus squared is unambiguous. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTwoMagnon
open Complex AdS5CFT4.Perturbative.BetheTwo
set_option backward.isDefEq.respectTransparency false

def zRap(u:ℝ):ℂ:=((u:ℂ)+I/2)/((u:ℂ)-I/2)

theorem rapidity_mod(u:ℝ):normSq (zRap u)=1:=by
  unfold zRap
  rw [normSq_div]
  have A:normSq ((u:ℂ)+I/2)=u^2+1/4:=by norm_num [normSq_apply,Complex.div_re,Complex.div_im];ring
  have B:normSq ((u:ℂ)-I/2)=u^2+1/4:=by norm_num [normSq_apply,Complex.div_re,Complex.div_im];ring
  rw [A,B,div_self (by positivity)]

theorem rapidity_nondegenerate(u:ℝ)(U:u≠0):zRap u^2≠1:=by
  have D:(u:ℂ)-I/2≠0:=by intro E;have T:=congrArg im E;simp at T
  intro H
  have E:zRap u=1∨zRap u= -1:=by
    have T:(zRap u-1)*(zRap u+1)=0:=by linear_combination H
    rcases mul_eq_zero.mp T with A|B
    · exact Or.inl (sub_eq_zero.mp A)
    · right;linear_combination B
  rcases E with E|E
  · have F:((u:ℂ)+I/2)=1*((u:ℂ)-I/2):=(div_eq_iff D).1 E
    have T:=congrArg im F
    norm_num at T
  · have F:((u:ℂ)+I/2)=(-1)*((u:ℂ)-I/2):=(div_eq_iff D).1 E
    have T:=congrArg re F
    simp at T
    apply U
    linarith

theorem true_rapidity_norm(m:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    siteNorm (2*m) (zRap u)=(((2*m:ℕ):ℝ)+2)*(((2*m:ℕ):ℝ)+1):=by
  have T:=rapidity_mod u
  rw [normSq_eq_norm_sq] at T
  have H:‖zRap u‖=1:=by nlinarith [norm_nonneg (zRap u)]
  exact true_periodic_norm _ _ H P (rapidity_nondegenerate u U)

private theorem nsPow(z:ℂ)(n:ℕ):normSq (z^n)=normSq z^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,normSq_mul,ih,pow_succ]

theorem measured_overlap_sq(m:ℕ)(u:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    normSq (overlap 2 (2*m) (zRap u))=
      (1/4:ℝ)^(2*m+1)*((((2*m:ℕ):ℝ)+2)^2)*((u^2+1/4)/u^2):=by
  rw [show overlap 2 (2*m) (zRap u)=_ from rapidity_readout m u U P]
  simp only [normSq_mul,nsPow,normSq_div]
  have A:normSq ((u:ℂ)-I/2)=u^2+1/4:=by norm_num [normSq_apply,Complex.div_re,Complex.div_im];ring
  rw [A,normSq_ofReal]
  have B:normSq ((((2*m:ℕ):ℂ))+2)=((((2*m:ℕ):ℝ)+2)^2):=by simp [normSq_apply];ring
  rw [B]
  norm_num [normSq_apply,Complex.div_re,Complex.div_im]
  ring <;> exact Or.inl True.intro

def physicalSquare(k J:ℕ)(lam:ℝ)(z:ℂ):ℝ:=
  (8*Real.pi^2/lam)^(J+2)/((J:ℝ)+2)*normSq (overlap k J z)/siteNorm J z

theorem normalized_k2(m:ℕ)(u lam:ℝ)(U:u≠0)(P:zRap u^(2*m+1)=1):
    physicalSquare 2 (2*m) lam (zRap u)=
      (8*Real.pi^2/lam)^(2*m+2)*(1/4:ℝ)^(2*m+1)*((u^2+1/4)/u^2)/
        (((2*m:ℕ):ℝ)+1):=by
  unfold physicalSquare
  rw [measured_overlap_sq m u U P,true_rapidity_norm m u U P]
  have N:(((2*m:ℕ):ℝ)+2)≠0:=by positivity
  have N':(((2*m:ℕ):ℝ)+1)≠0:=by positivity
  field_simp [N,N'] <;> ring

#print axioms normalized_k2
end AdS5CFT4.Perturbative.DefectTwoMagnon
