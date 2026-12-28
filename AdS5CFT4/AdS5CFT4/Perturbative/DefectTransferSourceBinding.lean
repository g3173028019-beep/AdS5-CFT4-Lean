import AdS5CFT4.Perturbative.DefectTransferReadoutJet

/-! Literal complex Baxter polynomial and auxiliary Zhukovsky transfer
for the physical weak two-root Konishi chart. No insertion of guessed
transfer coefficients: at every positive x=g² the literal Eq.(14)
with the selected physical first-order root path equals the real
summands previously differentiated. The positive square-root Q factor
in Eq.(15) is independently evaluated. This binds the actual right
jet to the original rational spectral ansatz; that ansatz is the
physical input, not an exact finite-volume guarantee. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Complex Finset SL2TreeHexagon

def Qpoly(s:ℝ)(z:ℂ):ℂ:=z^2-(s:ℂ)
def QImag(s t:ℝ):ℂ:=Qpoly s ((t:ℂ)*I)

theorem actual_pairQ(x:ℝ)(z:ℂ):Qpoly (sPath x) z=
    (z-(uPath x:ℂ))*(z+(uPath x:ℂ)):=by
  unfold Qpoly sPath
  push_cast
  ring

theorem QImag_exact(s t:ℝ):QImag s t= -((s+t^2:ℝ):ℂ):=by
  unfold QImag Qpoly
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

theorem sPath_pos(x:ℝ)(X:0≤x):0<sPath x:=by
  unfold sPath uPath
  exact sq_pos_of_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg u0pos
    (mul_nonneg (by positivity) X)))

theorem boundaryPath_pos(k:ℕ)(x:ℝ)(X:0≤x):0<boundaryPath k x:=by
  unfold boundaryPath
  exact add_pos_of_pos_of_nonneg (sPath_pos x X) (by positivity)

/-- Original deformed transfer summand, with g^4 included in every
term. At a=0 both cut-boundary fourth powers coincide. -/
def literalTerm(k:ℕ)(g:ℝ)(j:ℕ):ℂ:=
  (g:ℂ)^4*(xImag g (aSite k j))^4*
    (QImag (sPath (g^2)) ((k:ℝ)/2)*QImag (sPath (g^2)) (-(k:ℝ)/2))/
    (QImag (sPath (g^2)) (aSite k j-1/2)*QImag (sPath (g^2)) (aSite k j+1/2))

def literalTransfer(k:ℕ)(g:ℝ):ℂ:=∑j∈range k,literalTerm k g j

theorem literal_term_real(k:ℕ)(g:ℝ)(G:0<g)(j:ℕ):
    literalTerm k g j=(((boundaryPath k (g^2))^2*actualAtom (aSite k j) (g^2):ℝ):ℂ):=by
  unfold literalTerm
  rw [imaginary_fourth g (aSite k j) G.ne']
  simp_rw [QImag_exact]
  unfold boundaryPath actualAtom d
  push_cast
  simp only [neg_mul_neg,neg_sq]
  ring

theorem literal_transfer_real(k:ℕ)(g:ℝ)(G:0<g):
    literalTransfer k g=(((boundaryPath k (g^2))^2*transferSum k (g^2):ℝ):ℂ):=by
  unfold literalTransfer transferSum
  rw [mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  exact literal_term_real k g G j

def Qratio(s:ℝ)(k:ℕ):ℝ:=(s+1/4)*s/(s+(k:ℝ)^2/4)^2

theorem literal_Qratio(s:ℝ)(k:ℕ):
    QImag s (1/2)*QImag s 0/(QImag s ((k:ℝ)/2))^2=(Qratio s k:ℂ):=by
  simp_rw [QImag_exact]
  unfold Qratio
  push_cast
  simp only [neg_mul_neg,neg_sq]
  ring

theorem Qfactor_sqrt(k:ℕ)(x:ℝ)(X:0≤x):
    Real.sqrt (Qratio (sPath x) k)=kinematicRoot x/boundaryPath k x:=by
  unfold Qratio
  rw [Real.sqrt_div (by have S:=sPath_pos x X;positivity),
    Real.sqrt_sq_eq_abs]
  change Real.sqrt ((sPath x+1/4)*sPath x)/ |boundaryPath k x|= _
  rw [abs_of_pos (boundaryPath_pos k x X)]
  unfold kinematicRoot
  rw [mul_comm]

/-- i^4=1; the explicitly chosen positive sqrt branch for Qratio
matches the physical source at the weak root. The paired Gaudin
is the correct SU2 source first-order model. -/
def literalReadout(k:ℕ)(g:ℝ):ℂ:=
  literalTransfer k g*(Real.sqrt (Qratio (sPath (g^2)) k):ℂ)*
    (Real.sqrt (gaudinRatio (g^2)):ℂ)

theorem literal_readout_real(k:ℕ)(g:ℝ)(G:0<g):
    literalReadout k g=(reducedCoefficient k (g^2):ℂ):=by
  unfold literalReadout
  rw [literal_transfer_real k g G,Qfactor_sqrt k (g^2) (by positivity)]
  unfold reducedCoefficient boundarySum
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (boundaryPath_pos k (g^2) (by positivity)).ne']
  <;>ring

#print axioms actual_pairQ
#print axioms literal_transfer_real
#print axioms literal_Qratio
#print axioms literal_readout_real
end AdS5CFT4.Perturbative.DefectTransfer
