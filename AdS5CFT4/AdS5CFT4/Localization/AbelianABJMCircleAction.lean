import AdS5CFT4.Localization.CircleDualPhoton
import AdS5CFT4.Localization.CircleWilsonHolonomy
/-! # Rank-one opposite-level ABJM local bosonic action
The old 4/3 project has the non-Abelian CS transgression (including
total divergence) and rank-one compact-photon quotient. Here verify
only the actual rank-one normalization and first-order Abelian
local action needed to compare the 5/4 periodic compactification.
Use real-valued potentials, B=A_L−A_R (not half difference),
C=(A_L+A_R)/2. The diagonal BF term has coefficient k/(2π).
The original matter fields have unit relative charge, D Y=dY−iBY.
The diagonal compact flux is normalized to 2πℤ on the common
diagonal sector; a first-order dual photon σ has the opposite
sign to the old ABJM τ (σ=−τ). Its true first variation yields
B=dσ/k. Gauge-dressing the four complex fields then gives
ordinary kinetic gradients; this is a local classical bosonic
calculation, not quantum full N=8 equivalence.
-/
noncomputable section
open Real Complex Finset
namespace AdS5CFT4.Localization.AbelianABJMCircleAction
open CircleReduction CircleDualPhoton CircleWilsonHolonomy

abbrev Jet:=Fin 3→V3
abbrev C4:=Fin 4→ℂ
abbrev C4Jet:=Fin 4→Fin 3→ℂ
def curl(D:Jet):V3:=![D 1 2-D 2 1,D 2 0-D 0 2,D 0 1-D 1 0]
def cs(a:V3)(D:Jet):ℝ:=dot3 a (curl D)
def combination(c b:V3)(s:ℝ):V3:=fun i↦c i+s*b i
def combinationJet(DC DB:Jet)(s:ℝ):Jet:=fun i j↦DC i j+s*DB i j
def divergence(c b:V3)(DC DB:Jet):ℝ:=
  DC 0 1*b 2+c 1*DB 0 2-DC 0 2*b 1-c 2*DB 0 1+
  DC 1 2*b 0+c 2*DB 1 0-DC 1 0*b 2-c 0*DB 1 2+
  DC 2 0*b 1+c 0*DB 2 1-DC 2 1*b 0-c 1*DB 2 0
theorem actual_rank_one_CS(k:ℝ)(c b:V3)(DC DB:Jet):
    k/(4*Real.pi)*(cs (combination c b (1/2)) (combinationJet DC DB (1/2))-
      cs (combination c b (-1/2)) (combinationJet DC DB (-1/2)))=
    k/(2*Real.pi)*dot3 b (curl DC)-k/(4*Real.pi)*divergence c b DC DB:=by
  unfold cs combination combinationJet divergence curl
  simp [dot3_explicit]
  ring
/-- Actual derivative of every bond C_i B_j−C_j B_i; these are the
three terms of the explicit divergence above. -/
theorem boundary_bond_derivative(c b:V3)(DC DB:Jet)(i j l:Fin 3)
    (C B:ℝ→V3)
    (C0:∀a,C 0 a=c a)(B0:∀a,B 0 a=b a)
    (C1:∀a,HasDerivAt (fun t↦C t a) (DC i a) 0)
    (B1:∀a,HasDerivAt (fun t↦B t a) (DB i a) 0):
    HasDerivAt (fun t↦C t j*B t l-C t l*B t j)
      (DC i j*b l+c j*DB i l-DC i l*b j-c l*DB i j) 0:=by
  have H:=((C1 j).mul (B1 l)).sub ((C1 l).mul (B1 j))
  convert H using 1 <;> simp [Pi.mul_apply,Pi.sub_apply,C0,B0] <;> ring

def cov(b:V3)(Y:C4)(G:C4Jet):C4Jet:=fun I μ↦G I μ-Complex.I*(b μ:ℂ)*Y I
def freeLag(G:C4Jet):ℝ:=-∑I:Fin 4,∑μ:Fin 3,eta3 μ*Complex.normSq (G I μ)
def matterLag(b:V3)(Y:C4)(G:C4Jet):ℝ:=freeLag (cov b Y G)
def firstOrderLag(k:ℝ)(b f s:V3)(Y:C4)(G:C4Jet):ℝ:=
  matterLag b Y G+k/(2*Real.pi)*dot3 b f-dot3 f s/(2*Real.pi)
def fResidual(k:ℝ)(b s:V3):V3:=fun i↦(k*b i-s i)/(2*Real.pi)
theorem actual_fvariation(k:ℝ)(b f s h:V3)(Y:C4)(G:C4Jet)(t:ℝ):
    firstOrderLag k b (shiftVector f h t) s Y G-firstOrderLag k b f s Y G=
      t*dot3 h (fResidual k b s):=by
  unfold firstOrderLag shiftVector fResidual
  simp [dot3_explicit]
  ring
theorem actual_fderivative(k:ℝ)(b f s h:V3)(Y:C4)(G:C4Jet):
    HasDerivAt (fun t:ℝ↦firstOrderLag k b (shiftVector f h t) s Y G)
      (dot3 h (fResidual k b s)) 0:=by
  have E(t:ℝ):firstOrderLag k b (shiftVector f h t) s Y G=
    firstOrderLag k b f s Y G+t*dot3 h (fResidual k b s):=by
    linarith only [actual_fvariation k b f s h Y G t]
  simp_rw [E]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (dot3 h (fResidual k b s))).const_add
    (firstOrderLag k b f s Y G)
theorem f_stationary_iff{k:ℝ}(K:k≠0)(b s:V3):
    (∀h:V3,dot3 h (fResidual k b s)=0)↔b=fun μ↦s μ/k:=by
  constructor
  · intro H
    have E:=dot_nondegenerate _ H
    funext i
    have V:=congrFun E i
    change (k*b i-s i)/(2*Real.pi)=0 at V
    have D:2*Real.pi≠0:=by positivity
    have Q: k*b i-s i=0:=(div_eq_zero_iff.mp V).resolve_right D
    apply (eq_div_iff K).2
    linarith
  · rintro rfl h
    have E:fResidual k (fun μ↦s μ/k) s=0:=by
      funext i;unfold fResidual
      simp only [Pi.zero_apply]
      field_simp [K]
      <;>ring
    simp [E,dot3]
theorem actual_eliminated{k:ℝ}(K:k≠0)(f s:V3)(Y:C4)(G:C4Jet):
    firstOrderLag k (fun μ↦s μ/k) f s Y G=matterLag (fun μ↦s μ/k) Y G:=by
  unfold firstOrderLag
  simp [dot3_explicit]
  field_simp [K,Real.pi_ne_zero]
  <;>ring
#print axioms actual_rank_one_CS
#print axioms boundary_bond_derivative
#print axioms actual_fderivative
#print axioms f_stationary_iff
#print axioms actual_eliminated
end AdS5CFT4.Localization.AbelianABJMCircleAction
