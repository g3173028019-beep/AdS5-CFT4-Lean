import AdS5CFT4.Perturbative.ThreeGapGraph
import AdS5CFT4.Perturbative.ThreeMagnonPeriodic

/-! # The periodic scattering equation on the actual trace gap simplex -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon
set_option linter.unusedSimpArgs false
variable {K : Type*} [CommRing K]

def gapLap (F : ℕ→ℕ→ℕ→K) (r s t : ℕ) :=
    (if 0<r then 2*F r s t - F (r-1) (s+1) t - F (r-1) s (t+1) else 0)+
    (if 0<s then 2*F r s t - F (r+1) (s-1) t - F r (s-1) (t+1) else 0)+
    (if 0<t then 2*F r s t - F (r+1) s (t-1) - F r (s+1) (t-1) else 0)

theorem graph_readout {J : ℕ} (F : ℕ→ℕ→ℕ→K) (x : Config (J+1)) :
    graphH (fun a=>F a.r a.s a.t) x = gapLap F x.r x.s x.t := by
  rcases x with ⟨r,s,t,h⟩
  cases r <;> cases s <;> cases t <;>
    simp [graphH,edge,edge_value,atLeg,inc,dec,gapLap] <;> ring

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem physical_gap (r s t : ℕ) :
    (planarH (word3 r s t) : Pol ι R)=gapLap three r s t := by
  rw [three_body_action]
  unfold jump gapLap
  rw [←three_rot r s t,←three_rot r (s-1) (t+1),←three_rot (r+1) (s-1) t,
    three_rot t r s,three_rot (t-1) (r+1) s,three_rot (t-1) r (s+1)]
  simp only [Nat.pos_iff_ne_zero,ite_not]
  by_cases hr : r=0 <;> by_cases hs : s=0 <;> by_cases ht : t=0 <;> simp [hr,hs,ht] <;> ring

def sample (f : Wv) (r s _t : ℕ) := f 0 ((r:ℤ)+1) ((r:ℤ)+(s:ℤ)+2)

def gapWave (u v w : ℂ) := sample (wave u v w)

theorem invariant_under_shift (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (hp : u*v*w=1)
    (x y z h : ℤ) : wave u v w (x+h) (y+h) (z+h)=wave u v w x y z := by
  simp [wave_translate u v w hu hv hw,hp]

theorem sample_stencil (F : Wv) (sh : ∀ x y z h, F (x+h) (y+h) (z+h)=F x y z) (r s t : ℕ) :
    gapLap (sample F) r s t=ringH (r+s+t+3) F 0 ((r:ℤ)+1) ((r:ℤ)+(s:ℤ)+2) := by
  let y : ℤ := r+1
  let z : ℤ := (r:ℤ)+(s:ℤ)+2
  have xy : (0:ℤ)+1<y ↔ 0<r := by dsimp [y];omega
  have yz : y+1<z ↔ 0<s := by dsimp [y,z];omega
  have zx : z+1 < (0:ℤ)+(r+s+t+3:ℕ) ↔ 0<t := by dsimp [z];omega
  have e₁ (h : 0<r) : sample F (r-1) (s+1) t = F 0 (y-1) z := by
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  have e₂ (h : 0<r) : sample F (r-1) s (t+1) = F (0+1) y z := by
    have m : F (0+1) y z = F 0 (y-1) (z-1) := by simpa using sh 0 (y-1) (z-1) 1
    rw [m]
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  have e₃ (h : 0<s) : sample F (r+1) (s-1) t = F 0 (y+1) z := by
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  have e₄ (h : 0<s) : sample F r (s-1) (t+1) = F 0 y (z-1) := by
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  have e₅ : sample F (r+1) s (t-1) = F (0-1) y z := by
    rw [←sh (0-1) y z 1]
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  have e₆ : sample F r (s+1) (t-1) = F 0 y (z+1) := by
    unfold sample; congr 1 <;> dsimp [y,z] <;> omega
  change gapLap (sample F) r s t=ringH _ F 0 y z
  have e₀ : sample F r s t=F 0 y z := rfl
  rw [gapLap,ringH,e₀]
  simp only [xy,yz,zx,e₅,e₆]
  by_cases a : 0<r <;> by_cases b : 0<s <;>
    simp only [a,b,ite_true,ite_false,e₁,e₂,e₃,e₄] <;> ring

theorem gap_scattering_stencil (u v w : ℂ) (hu : u≠0) (hv : v≠0) (hw : w≠0) (hp : u*v*w=1)
    (r s t : ℕ) :
    gapLap (gapWave u v w) r s t =
      ringH (r+s+t+3) (wave u v w) 0 ((r:ℤ)+1) ((r:ℤ)+(s:ℤ)+2) :=
  sample_stencil _ (invariant_under_shift u v w hu hv hw hp) r s t

end AdS5CFT4.Perturbative.ThreeMagnon
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.physical_gap
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.gap_scattering_stencil
