import AdS5CFT4.Protected.QuarterMixedStructure
/-! Literal six-real-scalar null polarizations realizing the
selected mixed Wick tensor coefficient. A light null vector
can pair with both X and conjugate X, while sharing NO Y.
This separates the stripped color coefficient from the
specific physical polarization and the one-loop dimension
log. The separated conformal three-point law is physical input. -/
noncomputable section
namespace AdS5CFT4.Protected.QuarterMixed
open Complex Real Finset Filter
open AdS5CFT4.Perturbative AdS5CFT4.Perturbative.Quarter
open AdS5CFT4.Protected
open scoped ComplexConjugate

abbrev Flavor:=Fin 6→ℂ
def bilinear(A B:Flavor):ℂ:=∑i:Fin 6,A i*B i
def barFlavor(A:Flavor):Flavor:=fun i=>conj (A i)
def zScale:ℂ:=((Real.sqrt 2:ℝ):ℂ)⁻¹
def xPol:Flavor:=![zScale,Complex.I*zScale,0,0,0,0]
def yPol:Flavor:=![0,0,zScale,Complex.I*zScale,0,0]
def lightPol:Flavor:=![zScale,0,0,0,Complex.I*zScale,0]

lemma zScale_sq:zScale^2=1/2:=by
 unfold zScale
 rw [inv_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat,one_div]

theorem actual_null_flavors:
 bilinear xPol xPol=0∧bilinear yPol yPol=0∧bilinear lightPol lightPol=0∧
 bilinear xPol (barFlavor xPol)=1∧bilinear yPol (barFlavor yPol)=1∧
 bilinear lightPol (barFlavor lightPol)=1:=by
 have C:conj zScale=zScale:=by unfold zScale;rw [map_inv₀,Complex.conj_ofReal]
 norm_num [bilinear,xPol,yPol,lightPol,barFlavor,Fin.sum_univ_succ,map_mul,Complex.conj_I,C,
   ←pow_two,Complex.I_mul_I,zScale_sq] <;>ring_nf <;>constructor <;>rw [Complex.I_sq,zScale_sq] <;>norm_num

theorem actual_flavor_bridges:
 bilinear xPol lightPol=1/2∧bilinear (barFlavor xPol) lightPol=1/2∧
 bilinear yPol lightPol=0∧bilinear (barFlavor yPol) lightPol=0∧
 bilinear xPol (barFlavor yPol)=0:=by
 have C:conj zScale=zScale:=by unfold zScale;rw [map_inv₀,Complex.conj_ofReal]
 norm_num [bilinear,xPol,yPol,lightPol,barFlavor,Fin.sum_univ_succ,map_mul,Complex.conj_I,C,←pow_two,zScale_sq]

def physicalRFactor:ℂ:=(bilinear xPol lightPol)^2*(bilinear (barFlavor xPol) lightPol)^2*
 (bilinear yPol (barFlavor yPol))^2

theorem actual_R_factor:physicalRFactor=1/16:=by
 rw [physicalRFactor,actual_flavor_bridges.1,actual_flavor_bridges.2.1,actual_null_flavors.2.2.2.2.1]
 norm_num

theorem literal_D2_eigen(N:ℕ)(hN:N≠0):
 oneLoop (physicalP N)=0∧oneLoop (Dpoly N)=6*(N:P N)*Dpoly N:=by
 refine ⟨actual_zero N hN,?_⟩
 simpa [Dpoly] using (quartic_konishi (ι:=Fin N) (R:=ℂ))

/-- The supplied conformal source law has Δ_P=Δ_L=4,
Δ_D=4+6N a to first order, a=gYM²/(8π²). The independent
distance logarithms are relative to any selected nonzero
reference coefficient; its finite perturbative change is
not determined by this kinematic factor. -/
def dimensionShape(N:ℕ)(a rPD rPL rDL:ℝ):ℝ:=
 Real.exp (-6*(N:ℝ)*a*(Real.log rPD-Real.log rPL+Real.log rDL))

theorem actual_separated_log(N:ℕ)(rPD rPL rDL:ℝ):
 HasDerivAt (fun a=>dimensionShape N a rPD rPL rDL)
  (-6*(N:ℝ)*(Real.log rPD-Real.log rPL+Real.log rDL)) 0:=by
 unfold dimensionShape
 have H:=((((hasDerivAt_id' (0:ℝ)).const_mul (-6*(N:ℝ))).mul_const
    (Real.log rPD-Real.log rPL+Real.log rDL)).exp)
 convert H using 1 <;>simp

#print axioms actual_null_flavors
#print axioms actual_R_factor
#print axioms literal_D2_eigen
#print axioms actual_separated_log
end AdS5CFT4.Protected.QuarterMixed
