import AdS5CFT4.SUSY.ClassicalWeylFermionAction
/-! Assemble the actual bosonic and Grassmann fermionic local
classical densities. The original scalar boundary term is
retained explicitly. Also prove invertible Weyl transfer of
the actual gaugino equation on the chosen smooth carrier.
Quantum functional measure, all curved supersymmetry, and
global boundary/Stokes conditions remain separate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Gauge AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Moduli.LandauW
variable {N:ℕ}{K:Type*}
def spinScaleInv(u:Smooth):Smooth:=expS (lconst (3/2:ℂ)*u)
lemma actual_spinScale_inv(u:Smooth):spinScaleInv u*spinScale u=1:=by
 ext x
 change Complex.exp ((3/2:ℂ)*u.val x)*Complex.exp (-(3/2:ℂ)*u.val x)=1
 rw [←Complex.exp_add,show (3/2:ℂ)*u.val x+-(3/2:ℂ)*u.val x=0 by ring,Complex.exp_zero]
theorem actual_odd_shell_iff(u:Smooth)(T:Scalar4)(H:RealRead u T)
 (B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 curvedOddDirac u B Y (spinScale u • ψ)=0↔
 ClassicalSYM.dirac (pack B Y) ψ (reducedJet continuum ψ)=0:=by
 rw [actual_conformal_Dirac u T H,actual_original_Dirac]
 constructor
 · intro J
   have E:=congrArg (fun χ:Odd N K=>(a u*spinScaleInv u) • χ) J
   rw [smul_zero,smul_smul] at E
   have I:(a u*spinScaleInv u)*(b u*spinScale u)=1:=by
    rw [show (a u*spinScaleInv u)*(b u*spinScale u)=(a u*b u)*(spinScaleInv u*spinScale u) by ring,
     ab,actual_spinScale_inv,mul_one]
   rw [I,one_smul] at E
   exact E
 · intro J;rw [J,smul_zero]
abbrev FermionCarrier(K:Type*):=Grass Smooth (CoeffOdd Smooth K)
def totalOriginal(k:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):FermionCarrier K:=
 algebraMap Smooth (FermionCarrier K) (k*Gauge.density continuum 1 (weight w) (pack B Y))+
 ClassicalSYM.density (pack B Y) ψ (reducedJet continuum ψ)
def totalCurved(k:Smooth)(u:Smooth)(B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):FermionCarrier K:=
 algebraMap Smooth (FermionCarrier K) (k*curvedBosonic u B Y)+
 curvedOddDensity u B Y ψ
/-- Exact original local full classical action representative
under the genuine Weyl transfer. This accommodates the fixed
SYM overall bosonic coefficient k, without adjusting its
relative value to fit the covariance. k is spacetime constant
when interpreting k times the displayed scalar divergence as a
boundary flux. -/
theorem actual_full_classical_action(k:Smooth)(u:Smooth)(T:Scalar4)(H:RealRead u T)
 (B:Connection N Smooth)(Y:Scalars N)(ψ:Odd N K):
 totalCurved k u B Y (spinScale u • ψ)=totalOriginal k B Y ψ-
 algebraMap Smooth (FermionCarrier K) (2*k*boundary u Y):=by
 unfold totalCurved totalOriginal
 rw [actual_bosonic_action,actual_fermion_action u T H,mul_sub,map_sub]
 rw [show k*(2*boundary u Y)=2*k*boundary u Y by ring]
 abel
#print axioms actual_odd_shell_iff
#print axioms actual_full_classical_action
end AdS5CFT4.SUSY.ClassicalWeyl
