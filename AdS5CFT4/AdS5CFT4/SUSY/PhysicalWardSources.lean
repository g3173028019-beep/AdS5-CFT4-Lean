import AdS5CFT4.SUSY.PolarizationIncidence
import AdS5CFT4.SUSY.WardCrossing2222
import AdS5CFT4.Protected.StressTensorKinematics

/-! # Realize all two independent R-cross-ratio roots by true protected sources
Use two projective spinor lines and their rank-one Segre tensor in a four
dimensional complex subspace of the internal scalar six. This realizes the
entire affine (α,ᾱ) chart, including equal roots and α=0 or 1, with a single
nonvanishing normalization. These are not extra spacetime coordinates. -/
noncomputable section
namespace AdS5CFT4.SUSY.PhysicalWard
open AdS5CFT4.SUSY.Polarized AdS5CFT4.Protected.StressWick
open AdS5CFT4.SUSY.StressCross AdS5CFT4.Protected

abbrev Line := Fin 2→ℂ
def bracket (p q:Line) := p 0*q 1-p 1*q 0
def segre (p q:Line) : Source :=
  let A:=p 0*q 0;let B:=p 0*q 1;let C:=p 1*q 0;let D:=p 1*q 1
  ![A+D,Complex.I*(A-D),B-C,Complex.I*(B+C),0,0]

theorem segre_pair (p q s t:Line) : pol (segre p q) (segre s t)=2*bracket p s*bracket q t := by
  unfold pol; simp [segre,bracket,Fin.sum_univ_succ]
  linear_combination ((p 0*q 0-p 1*q 1)*(s 0*t 0-s 1*t 1)+
    (p 0*q 1+p 1*q 0)*(s 0*t 1+s 1*t 0))*Complex.I_sq

theorem segre_short (p q:Line) : ∃u v, tensor (segre p q)=blade u v := by
  apply (source_null_iff _).mp
  change pol (segre p q) (segre p q)=0; rw [segre_pair];simp [bracket,mul_comm]

def marks (a:ℂ) : Fin 4→Line := ![![1,0],![0,1],![1,1],![a,a-1]]
def sources (a b:ℂ) (i:Fin 4) := segre (marks a i) (marks b i)

theorem measured_sources (a b:ℂ) :
    let Y:=sources a b
    pol (Y 0) (Y 1)*pol (Y 2) (Y 3)=4 ∧
    sigma (Y 0) (Y 1) (Y 2) (Y 3)=a*b ∧
    StressWick.tau (Y 0) (Y 1) (Y 2) (Y 3)=(1-a)*(1-b) := by
  dsimp only;unfold sigma StressWick.tau sources
  simp only [segre_pair]; constructor
  · norm_num [bracket,marks] <;> ring
  · constructor <;> norm_num [bracket,marks] <;> ring

def Realized (a b:ℂ) := ∃Y:Fin 4→Source,
  (∀i,∃u v,tensor (Y i)=blade u v) ∧ pol (Y 0) (Y 1)*pol (Y 2) (Y 3)≠0 ∧
    sigma (Y 0) (Y 1) (Y 2) (Y 3)=a*b ∧
    StressWick.tau (Y 0) (Y 1) (Y 2) (Y 3)=(1-a)*(1-b)

theorem all_realized (a b:ℂ) : Realized a b := by
  obtain ⟨norm,S,T⟩:=measured_sources a b
  exact ⟨sources a b,fun i ↦ segre_short _ _,norm.trans_ne (by norm_num),S,T⟩

/-- It is enough to impose the Ward crossing test on realisable four-source
tensors. In particular the use of (a,b)=(0,0) in the converse is physical:
all four sources are nonzero and their two-point normalization is 4. -/
theorem physical_cross_iff (H:ℂ→ℂ→ℂ) (invC:ℂ) {z w:ℂ} (U:u z w≠0) (V:v z w≠0) :
    (∀a b:ℂ,Realized a b → a≠1 → b≠1 → defect (Ward2222.candidate H invC) z w a b=0) ↔ gap H z w=0 := by
  rw [← candidate_cross_iff H invC U V]
  exact ⟨fun h a b ↦ h a b (all_realized a b),fun h a b _ ↦ h a b⟩

#print axioms all_realized
#print axioms physical_cross_iff
end AdS5CFT4.SUSY.PhysicalWard
