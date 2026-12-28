import AdS5CFT4.Protected.TauFermionCompositeCurvature
/-! Actual charged fermion derivative after the local disk gauge
change. All spin components share the physical U(1) charge;
the Levi-Civita Clifford connection is inert under the scalar
phase. The cubic pure-gradient Q term cancels rather than
being counted as an independent physical vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Composite
open Complex Real AdS5CFT4.Protected.Tau.Disk

def phase(q θ:ℝ):ℂ:=Complex.exp (Complex.I*(q:ℂ)*(θ:ℂ))
def cov(q Q0:ℝ)(u du:ℂ):ℂ:=du-Complex.I*(q:ℂ)*(Q0:ℂ)*u

lemma phase_jet{α:ℝ→ℝ}{t d:ℝ}(h:HasDerivAt α d t)(q:ℝ):
 HasDerivAt (fun x=>phase q (α x)) (Complex.I*(q:ℂ)*(d:ℂ)*phase q (α t)) t:=by
 unfold phase
 simpa [mul_comm] using ((h.ofReal_comp.const_mul (Complex.I*(q:ℂ))).cexp)

theorem actual_connection_change(q Q0:ℝ){α:ℝ→ℝ}{t d:ℝ}
 (hα:HasDerivAt α d t){ψ:ℝ→ℂ}{v:ℂ}(hψ:HasDerivAt ψ v t):
 cov q (Q0+d) (phase q (α t)*ψ t) (deriv (fun s=>phase q (α s)*ψ s) t)=
 phase q (α t)*cov q Q0 (ψ t) v:=by
 rw [((phase_jet hα q).fun_mul hψ).deriv]
 unfold cov
 push_cast
 ring

theorem actual_triangle_to_disk{a b x y:ℝ}(hb:0<b)(h:x^2+y^2<1)(u v q:ℝ)
 {ψ:ℝ→ℂ}{dψ:ℂ}(hψ:HasDerivAt ψ dψ 0):
 cov q (Q (cayley a b (⟨x,y⟩:ℂ)) (deriv (cayley a b) (⟨x,y⟩:ℂ)*(⟨u,v⟩:ℂ)))
 (phase q (theta x y)*ψ 0)
 (deriv (fun t:ℝ=>phase q (theta (x+t*u) (y+t*v))*ψ t) 0)=
 phase q (theta x y)*cov q (diskQ (⟨x,y⟩:ℂ) (⟨u,v⟩:ℂ)) (ψ 0) dψ:=by
 have W:normSq (⟨x,y⟩:ℂ)<1:=by simpa [normSq_apply,pow_two] using h
 rw [actual_disk_Q hb W]
 have H:=actual_connection_change q (diskQ (⟨x,y⟩:ℂ) (⟨u,v⟩:ℂ))
   (actual_phase_jet h u v) hψ
 simp only [zero_mul,add_zero] at H
 rw [add_comm] at H
 exact H

/-- Nonzero disk curvature means the residual Q term cannot
itself be set to a pure locally exact one-form. -/
theorem nonzero_curvature{x y:ℝ}(h:x^2+y^2<1):curvature x y≠0:=by
 rw [actual_curvature h]
 exact div_ne_zero (by norm_num) (pow_ne_zero _ (gap_positive h).ne')

#print axioms actual_connection_change
#print axioms actual_triangle_to_disk
#print axioms nonzero_curvature
end AdS5CFT4.Protected.Tau.Composite
