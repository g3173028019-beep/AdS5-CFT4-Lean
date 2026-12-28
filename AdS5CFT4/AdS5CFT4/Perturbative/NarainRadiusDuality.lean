import AdS5CFT4.Perturbative.NarainZeroModeSpectrum

/-! Real charge-level R↔α'/R duality of the compact boson.
Both chirality weights follow from Noether charges, not imposed
by matching spectra. The oscillator level content, when adjoined,
is the usual free compact oscillator input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain

def dualR(R α:ℝ):ℝ:=α/R

theorem dualR_pos {R α:ℝ}(hR:0<R)(hα:0<α):0<dualR R α:=div_pos hα hR

theorem dualR_twice {R α:ℝ}(hR:0<R)(hα:0<α):dualR (dualR R α) α=R:=by
  unfold dualR
  field_simp [hR.ne',hα.ne']

theorem left_dual {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ):
    pLeft (dualR R α) α w n=pLeft R α n w:=by
  unfold pLeft dualR
  field_simp [hR.ne',hα.ne']
  ring

theorem right_dual {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ):
    pRight (dualR R α) α w n= -pRight R α n w:=by
  unfold pRight dualR
  field_simp [hR.ne',hα.ne']
  ring

theorem weight_dual {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ):
    hLeft (dualR R α) α w n=hLeft R α n w ∧
    hRight (dualR R α) α w n=hRight R α n w:=by
  constructor
  · unfold hLeft
    rw [left_dual hR hα]
  · unfold hRight
    rw [right_dual hR hα,neg_sq]

def levelMatch(n w:ℤ)(NL NR:ℕ):Prop:=(NL:ℤ)-(NR:ℤ)+n*w=0
def compactMass2(R α:ℝ)(n w:ℤ)(NL NR:ℕ)(aL aR:ℝ):ℝ:=
  ((n:ℝ)/R)^2+((w:ℝ)*R/α)^2+2/α*((NL:ℝ)+(NR:ℝ)-aL-aR)

theorem level_match_dual(n w:ℤ)(NL NR:ℕ):
    levelMatch w n NL NR↔levelMatch n w NL NR:=by
  unfold levelMatch
  rw [mul_comm w n]

theorem mass_dual {R α:ℝ}(hR:0<R)(hα:0<α)(n w:ℤ)(NL NR:ℕ)(aL aR:ℝ):
    compactMass2 (dualR R α) α w n NL NR aL aR=compactMass2 R α n w NL NR aL aR:=by
  unfold compactMass2 dualR
  field_simp [hR.ne',hα.ne']
  ring

#print axioms left_dual
#print axioms right_dual
#print axioms mass_dual
#print axioms level_match_dual
end AdS5CFT4.Perturbative.Narain
