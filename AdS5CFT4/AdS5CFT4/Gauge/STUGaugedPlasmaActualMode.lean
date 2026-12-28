import AdS5CFT4.Gauge.STUGaugedPlasmaPhysical
/-! Reconstruct true source potentials for each nonzero
growth root of the physical two-photon EFT pencil. They solve the
four-component local Maxwell boundary equations, with independent
neutralizing equilibrium charges, and the physical momentum
Ward row for the same current. This is not merely a determinant
condition on arbitrary auxiliary field components. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGaugedPlasma
open Complex Matrix Finset
open AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem actual_mode(S:Sigma)(n:R2)(w e:ℝ)(wp:0<w)(ep:0<e)(ell:ℂ)
    (root:polynomial S n w e ell=0)(nz:(e:ℂ)*ell≠0):
    let s:ℂ:=(e:ℂ)*ell
    ∃v:ℂ,∃a:C2,packMode v (fun i=>efield s (a i)/(e:ℂ))≠0∧
      (w:ℂ)*s*v=momentumForce n (fun i=>efield s (a i))∧
      ∀i:Fin 2,∀t j,mixed e (n i:ℂ)
        (currentLaw S n (fun j=>efield s (a j)) v i) s (a i) t j=0:=by
  let s:ℂ:=(e:ℂ)*ell
  obtain ⟨Z,Zn,ZZ⟩:=(measured_mode_iff S n w e ell).mp root
  let v:=Z 0
  let F:C2:=![Z 1,Z 2]
  have same:packMode v F=Z:=by ext i;fin_cases i <;>rfl
  rw [←same] at ZZ Zn
  let a:C2:=fun i=> -(e:ℂ)*F i/s
  have E:∀i:Fin 2,efield s (a i)=(e:ℂ)*F i:=by
    intro i;unfold efield a;field_simp [show s≠0 from nz]
  have D:∀i:Fin 2,efield s (a i)/(e:ℂ)=F i:=by
    intro i;rw [E];field_simp [Complex.ofReal_ne_zero.mpr ep.ne']
  change ∃v:ℂ,∃a:C2,packMode v (fun i=>efield s (a i)/(e:ℂ))≠0∧
      (w:ℂ)*s*v=momentumForce n (fun i=>efield s (a i))∧
      ∀i:Fin 2,∀t j,mixed e (n i:ℂ)
        (currentLaw S n (fun j=>efield s (a j)) v i) s (a i) t j=0
  refine ⟨v,a,?_,?_,?_⟩
  · simp only [show (fun i=>efield s (a i)/(e:ℂ))=F from funext D];exact Zn
  · rw [show (fun i=>efield s (a i))=(fun i=>(e:ℂ)*F i) from funext E]
    exact ((original_rows_rescaled S n w e ell v F ep wp).mp ZZ).1
  · apply (actual_mixed_two_photons e (fun i=>(n i:ℂ)) _ a s).mpr
    intro i
    rw [E i,show (fun j=>efield s (a j))=(fun j=>(e:ℂ)*F j) from funext E]
    exact ((original_rows_rescaled S n w e ell v F ep wp).mp ZZ).2 i

set_option maxHeartbeats 400000 in
theorem physical_actual_mode {Q:Charge}{G h e:ℝ}(gp:0<G)(hp:0<h)(qp:∀i,0≤Q i)
    (T:0<Temp Q 1 h)(ep:0<e)(H:0<Q 0∨0<Q 1)(ell:ℂ)
    (root:polynomial (sigma Q G h) (density Q G h) (w Q G h) e ell=0):
    let s:ℂ:=(e:ℂ)*ell
    s.re<0∧∃v:ℂ,∃a:C2,
      packMode v (fun i=>efield s (a i)/(e:ℂ))≠0∧
      (w Q G h:ℂ)*s*v=momentumForce (density Q G h) (fun i=>efield s (a i))∧
      ∀i:Fin 2,∀t j,mixed e (density Q G h i:ℂ)
        (currentLaw (sigma Q G h) (density Q G h) (fun j=>efield s (a j)) v i) s (a i) t j=0:=by
  have D:=physical_two_photon_damping gp hp qp T ep H ell root
  have N:(e:ℂ)*ell≠0:=by
    intro z;rw [z,Complex.zero_re] at D;exact (lt_irrefl 0) D
  exact ⟨D,actual_mode _ _ _ _ (STUCyclotron.physical_w_positive gp hp qp) ep ell root N⟩
#print axioms actual_mode
#print axioms physical_actual_mode
end AdS5CFT4.Gauge.STUGaugedPlasma
