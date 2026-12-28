import AdS5CFT4.Perturbative.SL2TwoCoordinateDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual arbitrary cyclic length L≥3 and two derivatives in the
one-loop noncompact SL(2) sector. The coincident derivative contact
row fixes a half-step cosine phase and the cyclic quantization
p(L+1)=2πn, unlike the compact SU(2) two-impurity shift. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwoCoordinate
open Real
set_option backward.isDefEq.respectTransparency false

def mode(L n:ℕ):ℝ:=2*π*n/(L+1)
def relativeWave {L:ℕ}(p:ℝ)(d:ZMod L):ℝ:=cos (p*((d.val:ℝ)+1/2))
def physicalWave(L n:ℕ):Wave L:=fun i j=>relativeWave (mode L n) (j-i)
def energy(p:ℝ):ℝ:=4-4*cos p

theorem mode_wrap(L n:ℕ):mode L n*((L:ℝ)+1)=(n:ℝ)*(2*π):=by
  unfold mode;field_simp [show (0:ℝ)<(L:ℝ)+1 by positivity] <;>ring

theorem relative_reflect {L:ℕ}[NeZero L](n:ℕ)(d:ZMod L):
    relativeWave (mode L n) (-d)=relativeWave (mode L n) d:=by
  by_cases D:d=0
  · simp [D]
  · letI:NeZero d:=⟨D⟩
    unfold relativeWave
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt d).le]
    rw [show mode L n*((L:ℝ)-(d.val:ℝ)+1/2)=(n:ℝ)*(2*π)-mode L n*((d.val:ℝ)+1/2) by
      linear_combination mode_wrap L n]
    rw [Real.cos_nat_mul_two_pi_sub]

theorem wave_symm {L:ℕ}[NeZero L](n:ℕ)(i j:ZMod L):
    physicalWave L n i j=physicalWave L n j i:=by
  unfold physicalWave
  rw [show i-j=-(j-i) by abel,relative_reflect]

theorem relative_next {L:ℕ}[NeZero L](N:2<L)(n:ℕ)(d:ZMod L):
    relativeWave (mode L n) (d+1)=cos (mode L n*((d.val:ℝ)+3/2)):=by
  unfold relativeWave
  rw [ZMod.val_add,ZMod.val_one'' (by omega)]
  by_cases W:d.val+1<L
  · rw [Nat.mod_eq_of_lt W,Nat.cast_add,Nat.cast_one]
    congr 1 <;> ring
  · have V:d.val+1=L:=by have J:=ZMod.val_lt d;omega
    rw [V,Nat.mod_self,Nat.cast_zero,zero_add]
    have T:(d.val:ℝ)+1=(L:ℝ):=by exact_mod_cast V
    rw [show mode L n*((d.val:ℝ)+3/2)=(n:ℝ)*(2*π)-mode L n/2 by
      linear_combination mode_wrap L n + mode L n*T]
    rw [cos_nat_mul_two_pi_sub]
    congr 1 <;> ring

theorem relative_prev {L:ℕ}[NeZero L](N:2<L)(n:ℕ){d:ZMod L}(D:d≠0):
    relativeWave (mode L n) (d-1)=cos (mode L n*((d.val:ℝ)-1/2)):=by
  have V:1≤d.val:=Nat.one_le_iff_ne_zero.mpr (fun E=>D ((ZMod.val_eq_zero d).mp E))
  unfold relativeWave
  rw [ZMod.val_sub (show (1:ZMod L).val≤d.val by rwa [ZMod.val_one'' (by omega)]),
    ZMod.val_one'' (by omega),Nat.cast_sub V,Nat.cast_one]
  congr 1 <;> ring

theorem relative_zero {L:ℕ}(n:ℕ):relativeWave (mode L n) (0:ZMod L)=cos (mode L n/2):=by
  simp [relativeWave]
  congr 1 <;> ring

theorem relative_one {L:ℕ}(N:2<L)(n:ℕ):
    relativeWave (mode L n) (1:ZMod L)=(2*cos (mode L n)-1)*relativeWave (mode L n) (0:ZMod L):=by
  unfold relativeWave
  rw [ZMod.val_one'' (by omega),ZMod.val_zero,Nat.cast_one,Nat.cast_zero,zero_add]
  let p:=mode L n
  change cos (p*(1+1/2))=(2*cos p-1)*cos (p*(1/2))
  rw [show p*(1+1/2)=p/2+p by ring,show p*(1/2)=p/2 by ring,cos_add]
  have E:cos (p/2-p)=cos (p/2):=by rw [show p/2-p= -(p/2) by ring,cos_neg]
  rw [cos_sub] at E
  linarith

theorem actual_coordinate_eigen {L:ℕ}[NeZero L](N:2<L)(n:ℕ)(i j:ZMod L):
    periodicAction (physicalWave L n) i j=energy (mode L n)*physicalWave L n i j:=by
  by_cases E:i=j
  · subst j
    rw [periodic_double_row]
    unfold physicalWave
    simp only [sub_self,add_sub_cancel_left,sub_sub_cancel]
    rw [relative_one N]
    unfold energy
    ring
  · rw [periodic_distinct_row _ _ _ E]
    unfold physicalWave
    rw [show j-(i+1)=j-i-1 by abel,show j-(i-1)=j-i+1 by abel,
      show j+1-i=j-i+1 by abel,show j-1-i=j-i-1 by abel]
    have Q:j-i≠0:=sub_ne_zero.mpr (Ne.symm E)
    rw [relative_next N,relative_prev N n Q]
    unfold relativeWave energy
    let p:=mode L n
    let x:=((j-i).val:ℝ)+1/2
    change 4*cos (p*x)-cos (p*((((j-i).val:ℝ))-1/2))-cos (p*((((j-i).val:ℝ))+3/2))-
      cos (p*((((j-i).val:ℝ))+3/2))-cos (p*((((j-i).val:ℝ))-1/2))=_
    rw [show p*((((j-i).val:ℝ))-1/2)=p*x-p by unfold x;ring,
      show p*((((j-i).val:ℝ))+3/2)=p*x+p by unfold x;ring,cos_sub,cos_add]
    ring

theorem mode_range{L n:ℕ}(N:0<n)(M:2*n<L+1):0<mode L n ∧ mode L n<π:=by
  have T:(2:ℝ)*n<(L:ℝ)+1:=by exact_mod_cast M
  unfold mode
  exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_lt_mul_of_pos_left T Real.pi_pos])⟩

theorem actual_coordinate_nonzero {L n:ℕ}(N:0<n)(M:2*n<L+1)(i:ZMod L):
    0<physicalWave L n i i:=by
  unfold physicalWave
  rw [sub_self,relative_zero]
  have P:=mode_range N M
  exact cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,P.1],by linarith [P.2]⟩

#print axioms actual_coordinate_eigen
#print axioms actual_coordinate_nonzero
end AdS5CFT4.Perturbative.SL2.TwoCoordinate
