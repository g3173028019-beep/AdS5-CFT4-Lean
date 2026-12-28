import AdS5CFT4.SUSY.DInstantonScalarKSE
import AdS5CFT4.SUSY.SchurIIBTensorSpinor

/-! Actual local gravitino supersymmetry dressing. The given
Euclidean AdS5×S5 Einstein metric and complex F5 remain the
same as the measured source-free background; the scalar stress
cancellation is already proven in Localization.DInstantonBPS
and Moduli.DInstantonEuclideanBackground. Let M be the actual
source-free linear superconnection matrix (Levi-Civita + F5)
in a regular chart component. The only new term in the retained
ε₊ equation is −iQ/2 from the actual IIB variation, since G3=0.
Using the standard Euclidean continuation rule
hep-th/9810128v2 Eqs.2.5,2.12 and the F5 term in
hep-th/0507087 Eq.2.6, prove the *exact* scalar conjugation for
every M, and hence in particular the physical continued matrix.
No new full Euclidean atlas or full IIB EOM derivation. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.EuInstanton
open AdS5CFT4.SUSY.EuInstanton
open AdS5CFT4.Localization.DInstantonCoordinates

def gravPlus(M:M32)(Q:ℂ)(u du:V32):V32:=du+M *ᵥ u-(Complex.I/2*Q) • u
def sourceFree(M:M32)(u du:V32):V32:=du+M *ᵥ u
def dressJet(f d:ℝ)(u du:V32):V32:=(-d/4*f) • u+f • du

theorem actual_dressed_jet{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(Q:AdS5CFT4.Localization.DInstantonCoordinates.q a x≠0)(i:I)
 {u:ℝ→V32}{du:V32}(hu:HasDerivAt u du 0):
 HasDerivAt (fun t=>waveFactor a g c (line x i t) • u t)
  (dressJet (waveFactor a g c x) (dφ a x g c i) (u 0) du) 0:=by
 have H:= (factor_derivative (g:=g) (c:=c) Gp Cp Q i).smul hu
 convert H using 1
 simp [dressJet,line0,add_comm]

theorem connection_cancel{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(i:I)(M:M32)(u du:V32):
 gravPlus M (Qcomp a x g c i) (waveFactor a g c x • u)
  (dressJet (waveFactor a g c x) (dφ a x g c i) u du)=
 (waveFactor a g c x) • sourceFree M u du:=by
 have Q:= (measured_currents (a:=a) (x:=x) Gp Cp i).2.2
 have E:Complex.I/2*Qcomp a x g c i= (↑(-dφ a x g c i/4):ℂ):=by
  rw [Q]
  push_cast
  ring_nf
  simp [pow_two,Complex.I_mul_I] <;> ring
 have B:(↑(-dφ a x g c i/4):ℂ) • (waveFactor a g c x • u)=
     (-dφ a x g c i/4:ℝ) • (waveFactor a g c x • u):=by
  ext j
  rfl
 rw [gravPlus,E,B,dressJet,sourceFree,Matrix.mulVec_smul]
 module

theorem gravPlus_iff_background{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(i:I)(M:M32)(u du:V32):
 gravPlus M (Qcomp a x g c i) (waveFactor a g c x • u)
  (dressJet (waveFactor a g c x) (dφ a x g c i) u du)=0 ↔sourceFree M u du=0:=by
 rw [connection_cancel Gp Cp]
 constructor
 · intro H
   exact (smul_eq_zero.mp H).resolve_left (factor_pos (a:=a) (x:=x) Gp Cp).ne'
 · intro H;rw [H,smul_zero]

/-- Gauge in hep-th/9810128 Eq.(4.3): the additional composite
U(1) gauge field can be set to zero, since its potential is
−iφ/2. The selected spinor rescales by H^(1/4), reversing the
previous H^(−1/4) exactly; the dilatino projection is unaffected. -/
def gaugeLambda(a:X)(g c:ℝ)(x:X):ℂ:=(-Complex.I/2)*(↑(AdS5CFT4.Localization.DInstantonBPS.phi a g c x):ℂ)
theorem gauge_lambda_jet{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(Q:AdS5CFT4.Localization.DInstantonCoordinates.q a x≠0)(i:I):
 HasDerivAt (fun t=>gaugeLambda a g c (line x i t)) (-Complex.I/2*(dφ a x g c i:ℂ)) 0:=by
 unfold gaugeLambda dφ
 exact ((phi_actual (g:=g) (c:=c) Gp Cp Q i).ofReal_comp).const_mul _
theorem pure_Q_gauge{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c)(i:I):
 Qcomp a x g c i+(-Complex.I/2)*(dφ a x g c i:ℂ)=0:=by
 rw [(measured_currents (a:=a) (x:=x) Gp Cp i).2.2]
 ring
theorem gauge_wave_inverse{a x:X}{g c:ℝ}(Gp:0<g)(Cp:0≤c):
 (AdS5CFT4.Localization.DInstantonBPS.field a g c x)^(1/4:ℝ)*waveFactor a g c x=1:=by
 rw [waveFactor,←rpow_add (AdS5CFT4.Localization.DInstantonBPS.positive Gp Cp)]
 norm_num
#print axioms actual_dressed_jet
#print axioms connection_cancel
#print axioms gravPlus_iff_background
#print axioms gauge_lambda_jet
#print axioms gauge_wave_inverse
end AdS5CFT4.SUSY.IIBSpin.EuInstanton
