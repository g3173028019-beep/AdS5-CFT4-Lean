import AdS5CFT4.Protected.TauFermionCompositeVertex
import AdS5CFT4.Protected.DilatinoKineticAngular
/-! The genuine ten-dimensional kinetic angular integral in
both selected spinor KK towers reduces the composite Q source
with *exactly the same* coefficient as the uncharged kinetic
term. No new angular profile is guessed for the source: the
two scalar legs are S5 singlets and Q is external. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Composite
open Real Complex Matrix MeasureTheory
open AdS5CFT4.Moduli AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SpinBilinear
open scoped ComplexConjugate

def fermionScale(G5 κ:ℝ):ℝ:=Real.sqrt (16*π*G5/κ)
lemma fermionScale_sq{G5 κ:ℝ}(h5:0<G5)(hk:0<κ):
 fermionScale G5 κ^2=16*π*G5/κ:=by
 unfold fermionScale
 rw [Real.sq_sqrt (by positivity)]

theorem actual_angular_source(k:ℕ)(heavy:Bool){L G10 G5 κ:ℝ}
 (hL:0<L)(h10:0<G10)(h5:0<G5)(hk:0<κ)(eh:EHZeroModeMatches L G10 G5)
 (q Q0:ℝ)(α β:V4)(i:Fin 5):
 Complex.I*kineticAngular k heavy L G10 κ
  ((fermionScale G5 κ:ℂ) • α)
  ((fermionScale G5 κ:ℂ) • ((-Complex.I*(q:ℂ)*(Q0:ℂ)) • β)) i=
 (q*Q0:ℝ)*pair α β (diracH*ga i):=by
 rw [kineticAngular_reduction k heavy hL h10 h5 eh,
   pair_left_smul,pair_right_smul,pair_right_smul,Complex.star_def,Complex.conj_ofReal]
 have S:((fermionScale G5 κ:ℝ):ℂ)^2=(16*π*G5/κ:ℝ):=by exact_mod_cast fermionScale_sq h5 hk
 have E:((κ/(16*π*G5):ℝ):ℂ)*(16*π*G5/κ:ℝ)=1:=by
   push_cast
   field_simp [show (κ:ℂ)≠0 by exact_mod_cast hk.ne',show (G5:ℂ)≠0 by exact_mod_cast h5.ne',
     show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero]
 calc _=(-Complex.I*Complex.I)*(((κ/(16*π*G5):ℝ):ℂ)*((fermionScale G5 κ:ℝ):ℂ)^2)*
    (q:ℂ)*(Q0:ℂ)*pair α β (diracH*ga i):=by ring
   _=_:=by rw [S,E,neg_mul,Complex.I_mul_I];push_cast;ring

theorem genuine_dilatino_source(k:ℕ)(heavy:Bool){L G10 G5 κ:ℝ}
 (hL:0<L)(h10:0<G10)(h5:0<G5)(hk:0<κ)(eh:EHZeroModeMatches L G10 G5)
 (x y u v:ℝ)(α β:V4)(i:Fin 5):
 Complex.I*kineticAngular k heavy L G10 κ
  ((fermionScale G5 κ:ℂ) • α)
  ((fermionScale G5 κ:ℂ) • ((-Complex.I*(3/2:ℂ)*(canonicalQ G5 x y u v:ℂ)) • β)) i=
 ((sourceVertex G5 (3/2) x y u v:ℝ):ℂ)*pair α β (diracH*ga i):=by
 rw [show (3/2:ℂ)=((3/2:ℝ):ℂ) by norm_num,
   actual_angular_source k heavy hL h10 h5 hk eh]
 rfl

#print axioms actual_angular_source
#print axioms genuine_dilatino_source
end AdS5CFT4.Protected.Tau.Composite
