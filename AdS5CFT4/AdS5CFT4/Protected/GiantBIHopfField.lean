import AdS5CFT4.Protected.GiantWorldvolumeMaxwellEL
import AdS5CFT4.Moduli.D3ElectromagneticLagrangeVariation

/-! A nonlinear Abelian Born-Infeld mode on the actual round S³
maximal sphere D3 worldvolume. The old physical quaternion frame
has curl +2 on a constant body-axis one-form, and dη=−2*η in its
orientation. Both fields are in that same axis. The dimensionless
fields include 2πα'/L². The constant axiodilaton is absorbed in
this local Maxwell normalization; its θ F∧F variation is a boundary
term and not included in the dynamical constitutive force. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI
open GiantFluct AdS4CFT3.OneLoop.Frame
open Complex Quaternion Matrix
open scoped Quaternion Classical

def axis(c:ℝ):Fin 3→ℝ:=![c,0,0]
def hopf(c:ℝ):VecField:=fun i _=>(axis c i:ℂ)

lemma spatial_const(c:ℝ)(i j:Fin 3)(q:H):E i (hopf c j) q=0:=by
 change fderiv ℝ (fun _:H=>(axis c j:ℂ)) q (frame i q)=0
 simp

lemma actual_hopf_curl(c:ℝ):bodyCurl (hopf c)=hopf (2*c):=by
 funext i q
 fin_cases i <;>simp [hopf,axis,bodyCurl,cartCurl,spatial_const]
lemma actual_hopf_div(c:ℝ)(q:H):bodyDiv (hopf c) q=0:=by
 simp [bodyDiv,spatial_const]

lemma actual_hopf_exterior(c:ℝ):bodyExterior (hopf c)=hodgeBody (hopf (-2*c)):=by
 rw [actual_exterior_hodge,actual_hopf_curl]
 congr 1
 funext i q
 fin_cases i <;>simp [hopf,axis,scaleVec] <;>ring

lemma actual_hopf_codiff(c:ℝ):bodyCodiff (hodgeBody (hopf c))=hopf (-2*c):=by
 have H(i:Fin 3)(q:H):DifferentiableAt ℝ (hopf c i) q:=by
  change DifferentiableAt ℝ (fun _:H=>(axis c i:ℂ)) q
  exact differentiableAt_const _
 rw [actual_codiff_hodge (hopf c) H,actual_hopf_curl]
 funext i q
 fin_cases i <;>simp [axis,hopf,scaleVec] <;>ring

lemma actual_hopf_time(a:ℝ→ℝ)(t:ℝ)(v:ℝ)(h:HasDerivAt a v t)(i:Fin 3)(q:H):
 HasDerivAt (fun s=>hopf (a s) i q) (hopf v i q) t:=by
 fin_cases i
 · simpa [hopf,axis] using h.ofReal_comp
 · simpa [hopf,axis] using hasDerivAt_const t (0:ℂ)
 · simpa [hopf,axis] using hasDerivAt_const t (0:ℂ)

/-- The local Lorentzian determinant of the physical induced round
metric at the maximal giant, for the actual F with E=adot and B=−2a. -/
def fieldMatrix(a e:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 fun i j=>gi i j-ti i*ti j+fieldStrength (axis e) (axis (-2*a)) i j

lemma native_field_matrix(a e:ℝ):
 fieldMatrix a e=AdS5CFT4.Moduli.D3BornInfeld.matrix (axis e) (axis (-2*a)):=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [fieldMatrix,fieldStrength,gi,ti,AdS5CFT4.Moduli.D3BornInfeld.matrix]

lemma actual_maximal_pullback(k:LocalMode)(i j:Fin 4):
 metric (Real.pi/2) k 0 i j=gi i j-ti i*ti j:=by
 simp [metric,Real.sin_pi_div_two,Real.cos_pi_div_two] <;>ring

theorem determinant_read(a e:ℝ):
 -(fieldMatrix a e).det=(1-e^2)*(1+4*a^2):=by
 rw [native_field_matrix,AdS5CFT4.Moduli.D3BornInfeld.actual_DBI_det]
 unfold AdS5CFT4.Moduli.D3BornInfeld.radicand AdS5CFT4.Moduli.D3BornInfeld.D
   AdS5CFT4.Moduli.D3BornInfeld.sq AdS5CFT4.Moduli.D3BornInfeld.dot
 simp [axis]
 ring

#print axioms actual_hopf_exterior
#print axioms actual_hopf_codiff
#print axioms determinant_read
end AdS5CFT4.Protected.GiantBI
