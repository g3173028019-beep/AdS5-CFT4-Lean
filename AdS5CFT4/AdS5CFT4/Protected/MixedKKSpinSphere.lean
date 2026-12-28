import AdS5CFT4.Protected.MixedKKScalarSphere
import AdS5CFT4.Protected.RoundFiveTwiceRaised
/-! The two real trace contractions in the (2,p,p−2) spin-two
spherical coupling. For an arbitrary harmonic homogeneous target of
degree p−2, not just another null linear power. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open KK.Polarization RoundFive MvPolynomial Finset
open RoundFive.GeneralMoment AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
open MeasureTheory
lemma cubic_lap_twice(n:ℕ)(u v:Six)(hu:scalar u u=0)(hv:scalar v v=0):
 lap (lap (cubicPoly (n+2) u v))=C (8*((n:ℂ)+2)*((n:ℂ)+1)*conj (scalar u v)^2)*lin (bar v)^n:=by
 rw [show n+2=(n+1)+1 by omega,cubic_lap (n+1) u v hu hv,mul_assoc,C_mul',map_smul,
    show lin (bar u)*lin (bar v)^(n+1)=mark n (bar u) (bar v) from rfl,marked_lap _ _ _ (bar_null hv),barScalar]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,Nat.cast_add,Nat.cast_one]
 rw [←mul_assoc,←map_mul];congr 2;ring
theorem all_spin_source(n:ℕ)(u v:Six)(F:P)(hu:scalar u u=0)(hv:scalar v v=0)(HF:F.IsHomogeneous n)(L:lap F=0):
 cubicSource (n+2) u v F=
 (harmonicScale (n+2):ℂ)/8*(8*((n:ℂ)+2)*((n:ℂ)+1)*scalar u v^2)*
 (n.factorial:ℂ)*eval v F:=by
 unfold cubicSource
 simp_rw [←cubic_read]
 have HG:(cubicPoly (n+2) u v).IsHomogeneous (n+4):=by convert poly_hom (n+2) u v using 1 <;>omega
 rw [twice_mirror n F _ HF HG L,cubic_lap_twice n u v hu hv,scale_left,reproduce n v F HF]
 simp only [map_mul,map_pow,map_add,map_natCast,map_one,Complex.conj_conj]
 rw [show conj (8:ℂ)=8 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal],show conj (2:ℂ)=2 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]]
 ring
/-- True full spherical pairing for all harmonic targets on the
spin-two tower. The scalar source has its own real Laplacian-
projected representative; no assumption of null-power spanning. -/
theorem spin_sewing(n:ℕ)(u v z:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hz:scalar z z=0):
 cubicSource (n+2) u v (lin z^n)=
 (harmonicScale (n+2):ℂ)/8*(8*((n:ℂ)+2)*((n:ℂ)+1)*scalar u v^2)*
 (n.factorial:ℂ)*scalar z v^n:=by
 rw [all_spin_source n u v _ hu hv (by simpa using (lin_hom z).pow n) (linpow_lap n z hz),map_pow,read_lin]
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.all_spin_source
#print axioms AdS5CFT4.Protected.MixedExchange.spin_sewing
