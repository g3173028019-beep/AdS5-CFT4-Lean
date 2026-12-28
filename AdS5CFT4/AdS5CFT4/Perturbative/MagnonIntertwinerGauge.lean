import AdS5CFT4.Perturbative.MagnonIntertwinerBraided
import AdS5CFT4.Perturbative.MagnonCentralCharacter
/-! # Undo the harmless fermion basis normalization.
The Q/S coproducts on arbitrary amplitudes transform under the actual
invertible diagonal rescaling of each site's fermionic doublet. Therefore
the ten-channel gauge-fixed solution is an intertwiner on the original
canonical unitary magnon Hilbert space, wherever the scalar normalization
is nonsingular. No physical scattering phase is fixed here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
open Complex
set_option backward.isDefEq.respectTransparency false
def weight (a:ℂ) (x:Ix):ℂ:=if x.1 then a⁻¹ else 1
def gauge (a e:ℂ) (w:Tensor) (x y:Ix):ℂ:=weight a x*weight e y*w x y
theorem gauge_cancel (a e:ℂ) (A:a≠0) (E:e≠0) (w:Tensor):
    gauge a e (gauge a⁻¹ e⁻¹ w)=w:=by
  funext x y;rcases x with ⟨p,i⟩;rcases y with ⟨q,j⟩
  cases p <;>cases q <;>simp [gauge,weight] <;>field_simp [A,E] <;>ring
theorem gauge_inject (a e:ℂ) (A:a≠0) (E:e≠0):Function.Injective (gauge a e):=by
  intro w z H
  have J:=congrArg (gauge a⁻¹ e⁻¹) H
  have X:=gauge_cancel a⁻¹ e⁻¹ (inv_ne_zero A) (inv_ne_zero E) w
  have Y:=gauge_cancel a⁻¹ e⁻¹ (inv_ne_zero A) (inv_ne_zero E) z
  simp only [inv_inv] at X Y
  simpa only [X,Y] using J
theorem gauge_Q (a b e f u:ℂ) (A:a≠0) (E:e≠0) (i j:Bool) (w:Tensor):
    gauge a e (braided u (qmap a b i j) (qmap e f i j) w)=
    braided u (qmap 1 (a*b) i j) (qmap 1 (e*f) i j) (gauge a e w):=by
  funext x y;rcases x with ⟨p,k⟩;rcases y with ⟨q,l⟩
  cases p <;>cases q <;>simp [gauge,weight,braided,qmap] <;>field_simp [A,E] <;>ring
theorem gauge_S (a c d e h k u:ℂ) (A:a≠0) (E:e≠0) (i j:Bool) (w:Tensor):
    gauge a e (braided u (smap c d j i) (smap h k j i) w)=
    braided u (smap (c/a) (a*d) j i) (smap (h/e) (e*k) j i) (gauge a e w):=by
  funext x y;rcases x with ⟨p,k'⟩;rcases y with ⟨q,l⟩
  cases p <;>cases q <;>simp [gauge,weight,braided,smap] <;>field_simp [A,E] <;>ring
def physicalScatter (g u v a e c h z:ℂ) (w:Tensor):Tensor:=
  gauge e⁻¹ a⁻¹ (scaledScatter (solution g u v (c/a) (h/e)) z (gauge a e w))
theorem gauge_readout (g u v a e c h z:ℂ) (A:a≠0) (E:e≠0) (w:Tensor):
    gauge e a (physicalScatter g u v a e c h z w)=
    scaledScatter (solution g u v (c/a) (h/e)) z (gauge a e w):=gauge_cancel e a E A _
theorem phys_Q (g u v a b e f c h z:ℂ) (A:a≠0) (E:e≠0)
    (B:a*b=bpar g u) (F:e*f=bpar g v)
    (H:residual g u v (c/a) (h/e)=0) (i j:Bool) (w:Tensor):
    physicalScatter g u v a e c h z (braided u (qmap a b i j) (qmap e f i j) w)=
    braided v (qmap e f i j) (qmap a b i j) (physicalScatter g u v a e c h z w):=by
  apply gauge_inject e a E A
  rw [gauge_readout _ _ _ _ _ _ _ _ A E,gauge_Q _ _ _ _ _ A E,gauge_Q _ _ _ _ _ E A,gauge_readout _ _ _ _ _ _ _ _ A E,B,F]
  funext x y;exact scaledQ _ _ _ _ _ _ (solve_Q _ _ _ _ _ H) _ _ _ _ _
theorem phys_S (g u v a c d e h k z:ℂ) (A:a≠0) (E:e≠0) (U:u≠0) (V:v≠0)
    (D:a*d=dpar g u (c/a)) (K:e*k=dpar g v (h/e))
    (H:residual g u v (c/a) (h/e)=0) (i j:Bool) (w:Tensor):
    physicalScatter g u v a e c h z (braided u⁻¹ (smap c d j i) (smap h k j i) w)=
    braided v⁻¹ (smap h k j i) (smap c d j i) (physicalScatter g u v a e c h z w):=by
  apply gauge_inject e a E A
  rw [gauge_readout _ _ _ _ _ _ _ _ A E,gauge_S _ _ _ _ _ _ _ A E,gauge_S _ _ _ _ _ _ _ E A,gauge_readout _ _ _ _ _ _ _ _ A E,D,K]
  funext x y;exact scaledS _ _ _ _ _ _ _ _ U V (solve_S _ _ _ _ _ H) _ _ _ _ _
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.phys_Q
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.phys_S
