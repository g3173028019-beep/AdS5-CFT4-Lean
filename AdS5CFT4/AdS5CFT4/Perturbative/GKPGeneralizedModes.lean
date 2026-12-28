import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! Actual selected homogeneous long (S,J) worldsheet quadratic
bosonic mode matrix. Source Frolov–Tirziu–Tseytlin hep-th/0611269
(2.22) is the physical gauge-fixed constant-coefficient action.
Its characteristic determinant and its two nontrivial frequencies
are independently computed, not assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Generalized
open Real Complex Matrix

def kinetic(κ μ n w:ℝ):Matrix (Fin 3) (Fin 3) ℂ :=
  let L:=((n^2-w^2:ℝ):ℂ)
  !![L,-2*Complex.I*μ*n,-2*Complex.I*κ*w;
     -2*Complex.I*μ*n,L,0;
     2*Complex.I*κ*w,0,L]

theorem kinetic_det(κ μ n w:ℝ):
    (kinetic κ μ n w).det=((n^2-w^2)*( (n^2-w^2)^2+4*μ^2*n^2-4*κ^2*w^2):ℝ):=by
  rw [Matrix.det_fin_three]
  simp [kinetic]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem kinetic_physical(κ μ ν n w:ℝ)(H:μ^2=κ^2-ν^2):
    (kinetic κ μ n w).det=
      ((n^2-w^2)*((w^2-n^2-2*κ^2)^2-4*(κ^4+n^2*ν^2)):ℝ):=by
  rw [kinetic_det]
  congr 1
  rw [H]
  ring

def normPlus(u p:ℝ):ℝ:=p^2+2+2*√(1+p^2*u^2)
def normMinus(u p:ℝ):ℝ:=p^2+2-2*√(1+p^2*u^2)

theorem normPlus_nonneg(u p:ℝ):0≤normPlus u p:=by unfold normPlus;positivity

theorem normMinus_nonneg(u p:ℝ)(U: u^2≤1):0≤normMinus u p:=by
  unfold normMinus
  have P:0≤1+p^2*u^2:=by positivity
  have H:2*√(1+p^2*u^2)≤p^2+2:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt P]
    nlinarith only [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr U),sq_nonneg (p^2)]
  linarith

theorem norm_product(u p:ℝ):
    normPlus u p*normMinus u p=p^2*(p^2+4-4*u^2):=by
  unfold normPlus normMinus
  have H:=sq_sqrt (show 0≤1+p^2*u^2 by positivity)
  nlinarith only [H]

theorem norm_plus_root(u p:ℝ):
    (normPlus u p-p^2-2)^2-4*(1+p^2*u^2)=0:=by
  unfold normPlus
  nlinarith only [sq_sqrt (show 0≤1+p^2*u^2 by positivity)]

theorem norm_minus_root(u p:ℝ):
    (normMinus u p-p^2-2)^2-4*(1+p^2*u^2)=0:=by
  unfold normMinus
  nlinarith only [sq_sqrt (show 0≤1+p^2*u^2 by positivity)]

def mixedFreq(u p:ℝ):ℝ:=√(normPlus u p)+√(normMinus u p)
def mixedShape(u p:ℝ):ℝ:=√(4*u^2+(p+√(p^2+4-4*u^2))^2)

theorem mixed_shape(u p:ℝ)(P:0≤p)(U:u^2≤1):mixedFreq u p=mixedShape u p:=by
  have A:=normPlus_nonneg u p
  have B:=normMinus_nonneg u p U
  have C:0≤p^2+4-4*u^2:=by nlinarith [sq_nonneg p]
  have H:√(normPlus u p)*√(normMinus u p)=p*√(p^2+4-4*u^2):=by
    rw [←sqrt_mul A,norm_product,sqrt_mul (sq_nonneg p),sqrt_sq P]
  have G:0≤mixedFreq u p:=by unfold mixedFreq;positivity
  have J:0≤mixedShape u p:=sqrt_nonneg _
  have S:(mixedFreq u p)^2=(mixedShape u p)^2:=by
    unfold mixedFreq mixedShape
    rw [sq_sqrt (by positivity)]
    have E: (√(normPlus u p)+√(normMinus u p))^2=
        normPlus u p+normMinus u p+2*p*√(p^2+4-4*u^2):=by
      calc
        _=(√(normPlus u p))^2+(√(normMinus u p))^2+
          2*(√(normPlus u p)*√(normMinus u p)):=by ring
        _=_:=by rw [sq_sqrt A,sq_sqrt B,H];ring
    rw [E]
    unfold normPlus normMinus
    nlinarith only [sq_sqrt C]
  exact (sq_le_sq₀ G J).mp S.le |>.antisymm ((sq_le_sq₀ J G).mp S.ge)

#print axioms kinetic_physical
#print axioms mixed_shape
end AdS5CFT4.Perturbative.GKP.Generalized
