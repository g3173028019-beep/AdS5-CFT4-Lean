import AdS5CFT4.SUSY.CoulombMassiveConservation
import AdS5CFT4.Moduli.CoulombStaticRootCharge
/-! Bind the central charges of the external massive
Ward algebra to independently measured finite-color
W roots in the original SYM scalar potential. The
common vev coordinate is in mass units (the physical
coupling is absorbed). No additional mass ansatz.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin
open AdS5CFT4.Moduli
variable {N:ℕ}

def oneVeV(v:Fin N→ℝ):Positions N:=fun a I=>if I=0 then v a else 0
lemma displacement_collinear(v:Fin N→ℝ)(colors:Fin 4→Fin N)(i:Fin 4):
 displacement (oneVeV v) (colors i) (colors (i+1))=
 fun I=>if I=0 then rootCharge v colors i else 0:=by
 funext I;by_cases H:I=0 <;>simp [displacement,oneVeV,H,rootCharge]
theorem actual_root_mass(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)(i:Fin 4):
 Complex.normSq (eta (rootMomentum v colors p i))=
 massSq (displacement (oneVeV v) (colors i) (colors (i+1))):=by
 rw [actual_central_norm,displacement_collinear]
 simp [rootMomentum,massSq]
theorem actual_color_central(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)
 (i:Fin 4)(Z:Color N):
 Moduli.bracket (StaticForce.compactDiag 1 v) Z (colors i) (colors (i+1))=
 Complex.I*eta (rootMomentum v colors p i)*Z (colors i) (colors (i+1)):=by
 rw [StaticForce.original_bracket_charge,StaticForce.photon_charge_pair]
 simp [eta,rootMomentum,rootCharge]
theorem actual_collinear_shell(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)(i:Fin 4):
 sq6 (rootMomentum v colors p i)=0↔
 (p i).square= -massSq (displacement (oneVeV v) (colors i) (colors (i+1))):=by
 rw [←actual_root_mass v colors p i,actual_central_norm]
 unfold sq6
 change (p i).square+(rootMomentum v colors p i).u^2+(rootMomentum v colors p i).v^2=0↔_
 constructor <;>intro E <;>linarith only [E]
#print axioms actual_root_mass
#print axioms actual_color_central
#print axioms actual_collinear_shell
end AdS5CFT4.SUSY.CoulombHelicity
