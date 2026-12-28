import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! Actual GKP scalar isotopic Bethe roots for two holes.
Source Basso–Rej arXiv:1306.1741 Eq.(78) and (87), the
asymptotic long-string Bethe-Yang equations are physical
inputs. Center the two real hole rapidities at ±δ; the
flavor-singlet ansatz has two central b roots ±q and a,c
roots at zero. Solve their genuine rational equations, not
assign the three final scattering channel factors. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Holes
open Complex

def phase (x a:ℝ):ℂ:=((x:ℂ)+(a:ℂ)*I)/((x:ℂ)-(a:ℂ)*I)

theorem den_ne(x a:ℝ)(A:a≠0):((x:ℂ)-(a:ℂ)*I)≠0:=by
  intro H
  have E:=congrArg Complex.im H
  simp [Complex.mul_im] at E
  exact A E

theorem phase_reversal(x a:ℝ)(A:a≠0):phase x a*phase x (-a)=1:=by
  unfold phase
  have B:=den_ne x a A
  have C:=den_ne x (-a) (neg_ne_zero.mpr A)
  simp only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] at C ⊢
  field_simp [B,C] <;> ring

theorem phase_negx(x a:ℝ)(A:a≠0):phase (-x) a=phase x (-a):=by
  unfold phase
  have B:=den_ne (-x) a A
  have C:=den_ne x (-a) (neg_ne_zero.mpr A)
  simp only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] at B C ⊢
  field_simp [B,C] <;> ring

theorem phase_scale(q:ℝ):phase (2*q) 1=phase q (1/2):=by
  have A:=den_ne (2*q) 1 (by norm_num)
  have B:=den_ne q (1/2) (by norm_num)
  unfold phase
  push_cast at A B ⊢
  field_simp [A,B] <;> ring

def centralL(δ q:ℝ):ℂ:=phase (q-δ) (1/2)*phase (q+δ) (1/2)
def centralR(q:ℝ):ℂ:=phase (2*q) 1*phase q (-(1/2))*phase q (-(1/2))
def wingEquation(q:ℝ):ℂ:=phase (-q) (-(1/2))*phase q (-(1/2))

theorem wing_solved(q:ℝ):wingEquation q=1:=by
  unfold wingEquation
  rw [phase_negx _ _ (by norm_num),show -(-(1/2:ℝ))=1/2 by ring]
  exact phase_reversal q _ (by norm_num)

theorem centralR_reduce(q:ℝ):centralR q=phase q (-(1/2)):=by
  unfold centralR
  rw [phase_scale,phase_reversal q (1/2) (by norm_num),one_mul]

theorem central_iff(δ q:ℝ):centralL δ q=centralR q ↔
    3*q^2=δ^2+1/4:=by
  rw [centralR_reduce]
  have A:=den_ne (q-δ) (1/2) (by norm_num)
  have B:=den_ne (q+δ) (1/2) (by norm_num)
  have C:=den_ne q (-(1/2)) (by norm_num)
  unfold centralL phase
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg,neg_mul,sub_neg_eq_add] at A B C ⊢
  constructor
  · intro H
    field_simp [A,B,C] at H
    have E:=congrArg Complex.im H
    simp [Complex.mul_im,Complex.mul_re] at E
    norm_num at E
    nlinarith only [E]
  · intro H
    field_simp [A,B,C]
    apply Complex.ext <;>
      simp [Complex.mul_im,Complex.mul_re] <;> norm_num <;>
      nlinarith only [H]

def qRoot(δ:ℝ):ℝ:=Real.sqrt ((δ^2+1/4)/3)

theorem qroot_pos(δ:ℝ):0<qRoot δ:=Real.sqrt_pos.mpr (by positivity)
theorem qroot_sq(δ:ℝ):3*(qRoot δ)^2=δ^2+1/4:=by
  unfold qRoot
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem actual_singlet_roots(δ:ℝ):
    wingEquation (qRoot δ)=1 ∧ centralL δ (qRoot δ)=centralR (qRoot δ) ∧
      centralL δ (-qRoot δ)=centralR (-qRoot δ):=by
  refine ⟨wing_solved _,(central_iff _ _).mpr (qroot_sq _),(central_iff _ _).mpr ?_⟩
  rw [neg_sq,qroot_sq]

theorem actual_positive_root_unique(δ q:ℝ)(Q:0≤q)(H:centralL δ q=centralR q):
    q=qRoot δ:=by
  have E: q^2=(qRoot δ)^2:=by linarith only [(central_iff δ q).mp H,qroot_sq δ]
  exact le_antisymm ((sq_le_sq₀ Q (qroot_pos δ).le).mp E.le)
    ((sq_le_sq₀ (qroot_pos δ).le Q).mp E.ge)

#print axioms actual_singlet_roots
#print axioms actual_positive_root_unique
end AdS5CFT4.Perturbative.O6Holes
