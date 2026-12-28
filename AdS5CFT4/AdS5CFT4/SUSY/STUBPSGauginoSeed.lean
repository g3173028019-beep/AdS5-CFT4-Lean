import AdS5CFT4.SUSY.STUBPSRadialSpinor

/-! The actual nonzero radial KSE seed solves *every* tangent
gaugino variation. For the selected genuinely unequal charge case
Q₀≠Q₁, the original variation also forces the projector, using
one explicit real special-geometry tangent d=(1,−1,0).
For equal charges this particular vector-multiplet variation is
identically zero and is not assumed to force the projector. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS

theorem gaugino_from_projection {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)
 (v:V4)(H:project (k Q g r) (f Q g r) *ᵥ v=v)(d:Fin 3→ℝ)(dt:tangent d):
 rawGaugino Q g r d *ᵥ v=0:=by
 rw [actual_gaugino_factor qp rp d dt,Matrix.smul_mulVec,←Matrix.mulVec_mulVec,
  Matrix.sub_mulVec,Matrix.one_mulVec,H,sub_self,Matrix.mulVec_zero,smul_zero]

theorem radial_gaugino {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(gp:0<g)(rp:0<r)
 (v:V4)(hj:J *ᵥ v= -v)(d:Fin 3→ℝ)(dt:tangent d):
 rawGaugino Q g r d *ᵥ radialWave Q g r v=0:=
 gaugino_from_projection qp rp _ (radial_project gp rp v hj) d dt

def chosenTangent:Fin 3→ℝ:=![1,-1,0]
lemma chosen_tangent:tangent chosenTangent:=by
 norm_num [tangent,chosenTangent,Fin.sum_univ_three]
lemma chosen_S {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r):
 S Q r chosenTangent= -(2/r)*(1/h Q r 0-1/h Q r 1):=by
 unfold S chosenTangent elld
 simp only [Fin.sum_univ_three]
 norm_num
 rw [harmonic_read Q qp rp 0,harmonic_read Q qp rp 1]
 ring
lemma chosen_S_ne {Q:Charges}{r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(hq:Q 0≠Q 1):
 S Q r chosenTangent≠0:=by
 rw [chosen_S qp rp]
 apply mul_ne_zero
 · exact neg_ne_zero.mpr (div_ne_zero (by norm_num) rp.ne')
 · apply sub_ne_zero.mpr
   intro H
   have hH:h Q r 0=h Q r 1:=by
    field_simp [(hp Q qp r 0).ne',(hp Q qp r 1).ne'] at H
    exact H.symm
   unfold h at hH
   apply hq
   field_simp [rp.ne'] at hH
   linarith

theorem actual_gaugino_iff_unequal {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(hq:Q 0≠Q 1)(v:V4):
 (∀d:Fin 3→ℝ,tangent d → rawGaugino Q g r d *ᵥ v=0)↔
 project (k Q g r) (f Q g r) *ᵥ v=v:=by
 constructor
 · intro G
   have H:=G chosenTangent chosen_tangent
   rw [actual_gaugino_factor qp rp chosenTangent chosen_tangent,
     Matrix.smul_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec] at H
   have E:(-Real.exp (-U Q r)*S Q r chosenTangent/4:ℝ)≠0:=
     div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Real.exp_pos _).ne') (chosen_S_ne qp rp hq)) (by norm_num)
   have F:((f Q g r:ℝ):ℂ)*Complex.I≠0:=
     mul_ne_zero (by exact_mod_cast (fp Q g r).ne') Complex.I_ne_zero
   have hR:= (smul_eq_zero.mp ((smul_eq_zero.mp H).resolve_left E)).resolve_left F
   have K:=congrArg (fun w:V4=>R *ᵥ w) hR
   rw [Matrix.mulVec_mulVec,R_sq,Matrix.one_mulVec,Matrix.mulVec_zero,Matrix.sub_mulVec,
     Matrix.one_mulVec,sub_eq_zero] at K
   exact K.symm
 · intro H d dt
   exact gaugino_from_projection qp rp v H d dt
#print axioms radial_gaugino
#print axioms actual_gaugino_iff_unequal
end AdS5CFT4.SUSY.STUBPS
