import AdS5CFT4.Protected.InternalG3TauSourceLocal
/-! The non-normalizable result is not zero: at the selected
extremal dimensions q=k+2,p=k+6, the inward normal derivative
has a nonzero factorized local boundary atom. Multiply by L³
and by half for the original divergence vertex; the angular,
canonical-source, pseudoaction and possible boundary variational
coefficients are left separate. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
open Filter Real MeasureTheory Set
open AdS5CFT4.Protected.Witten
open scoped Topology
lemma source_norm_real(d:ℕ)(hd:2<d):sourceNorm d=((d:ℝ)-1)*((d:ℝ)-2)/π^2:=by
 unfold sourceNorm
 rw [mass_four (by exact_mod_cast hd),inv_div]

theorem factorized_inward_half_flux(k:ℕ)(hk:0<k)(L:ℝ)(hL:0<L){e B:ℝ}(he:0<e)
 (x y w:E4)(hx:w≠x)(hy:w≠y)(chi:E4→ℝ)(hm:Measurable chi)(hc:ContinuousAt chi w)
 (bd:∀X,|chi X|≤B)(supp:∀X,chi X≠0→e≤dist X x^2∧e≤dist X y^2):
 Tendsto (fun z=> L^3/2*(∫X:E4,chi X*sourceFlux (k+2) z X x y w)) (𝓝[>] 0)
 (𝓝 (-12*L^3*(k:ℝ)*(k+1)/π^4*testValue (k+2) x y w chi)):=by
 have T:=(actual_local_extremal_flux (k+2) (by omega) he x y w hx hy chi hm hc bd supp).const_mul (L^3/2)
 rw [source_norm_real (k+2) (by omega),source_norm_real 4 (by decide)] at T
 push_cast at T
 convert T using 2
 <;> ring

theorem nonzero_source_atom(k:ℕ)(hk:0<k)(L:ℝ)(hL:0<L)(x y w:E4)(hx:w≠x)(hy:w≠y)
 (chi:E4→ℝ)(atw:chi w=1):
 -12*L^3*(k:ℝ)*(k+1)/π^4*testValue (k+2) x y w chi<0:=by
 have A:0<dist w x:=dist_pos.mpr hx
 have B:0<dist w y:=dist_pos.mpr hy
 have C:0<(k:ℝ):=by exact_mod_cast hk
 have D:0<testValue (k+2) x y w chi:=by
   unfold testValue short
   rw [atw]
   positivity
 have E:0<12*L^3*(k:ℝ)*(k+1)/π^4:=by positivity
 rw [show -12*L^3*(k:ℝ)*(k+1)/π^4= -(12*L^3*(k:ℝ)*(k+1)/π^4) by ring]
 exact mul_neg_of_neg_of_pos (neg_neg_of_pos E) D

#print axioms factorized_inward_half_flux
#print axioms nonzero_source_atom
end AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
