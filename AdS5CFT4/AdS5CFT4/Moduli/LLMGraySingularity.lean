import AdS5CFT4.Moduli.LLMGraySphereChart
import AdS5CFT4.Moduli.LLMGrayAxisSymmetry
import AdS5CFT4.Moduli.LLMGrayWarp

/-! The half-gray LLM limit has a genuine ten-dimensional curvature
singularity at the center as y↓0. The measured quantity is the ambient
sectional curvature of a unit two-plane with one direction on each
distinct geometric S³, not a coordinate Ricci component. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Gray
open Real Set Metric MeasureTheory Filter Mixed Matrix
open scoped Topology Matrix
def bg(H u v:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![-H,-H*u,-H*v,0; -H*u,1/H-H*u^2,-H*u*v,0; -H*v,-H*u*v,1/H-H*v^2,0; 0,0,0,1/H]
def ig(H u v:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![-1/H+H*(u^2+v^2),-H*u,-H*v,0; -H*u,H,0,0; -H*v,0,H,0; 0,0,0,H]
theorem original_base_inverse {h:ℝ}(hn:h≠0)(u v:ℝ):bg h u v*ig h u v=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [bg,ig,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>field_simp <;>ring
def compV(R:ℝ)(q:Fin 4→ℝ)(V:ℝ→ℝ→ℝ→ℝ):ℝ:=
  (∫p:ℂ in ball 0 R,V (q 1-p.re) (q 2-p.im) (q 3))/2
def invBase(R:ℝ)(q:Fin 4→ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  ig (warpfun hInv R q) (compV R q VX) (compV R q VY)
def halfChart(R:ℝ):BlockChart where
  B q:=bg (warpfun hInv R q) (compV R q VX) (compV R q VY)
  P:=warpfun spherePlus R
  M:=warpfun sphereMinus R
  plus:=sphereChart
  minus:=sphereChart
def center(y:ℝ):ChartPoint:=(point y,0,0)
theorem read_warps {R y:ℝ}(hr:0<R)(hy:0<y):
    warpfun hInv R (point y)=H R y ∧ warpfun spherePlus R (point y)=P R y ∧
    warpfun sphereMinus R (point y)=M R y:=by
  simpa [warpfun,xy,point,show (⟨0,0⟩:ℂ)=0 from rfl,axis_input hr hy] using axis_warps hr hy
theorem axis_original_inverse {R y:ℝ}(hr:0<R)(hy:0<y):
    Matrix.of ((halfChart R).B (point y))*invBase R (point y)=1:=by
  apply original_base_inverse;rw [(read_warps hr hy).1];unfold H;positivity [posD hr y]
def curvature(R y:ℝ)(i j:Fin 3):ℝ:=
  let c:=halfChart R
  let q:=center y
  riemann c q (inv (invBase R q.1) (c.P q.1) (c.M q.1)) (chartJet c q) (.p i) (.m j)/(c.P q.1*c.M q.1)
theorem actual_section {R y:ℝ}(hr:0<R)(hy:0<y)(i j:Fin 3):curvature R y i j=Ksection R y:=by
  let J:=chartJet (halfChart R) (center y)
  have dp(k:Fin 4):J.dP k=if k=3 then dP R y else 0:=axisD_warp spherePlus R hy (P R)
    (fun s hs↦by rw [axis_input hr hs];exact (axis_warps hr hs).2.1) (axis_slopes hr hy).1 k
  have dm(k:Fin 4):J.dM k=if k=3 then dM R y else 0:=axisD_warp sphereMinus R hy (M R)
    (fun s hs↦by rw [axis_input hr hs];exact (axis_warps hr hs).2.2) (axis_slopes hr hy).2 k
  have reads:=read_warps hr hy
  have ih:(invBase R (point y)) 3 3=H R y:=by simpa [invBase,ig] using reads.1
  change riemann (halfChart R) (center y) (inv (invBase R (point y)) (warpfun spherePlus R (point y)) (warpfun sphereMinus R (point y)))
    J (.p i) (.m j)/(warpfun spherePlus R (point y)*warpfun sphereMinus R (point y))=_
  rw [reads.2.1,reads.2.2];exact height_section _ _ _ J _ _ _ _ _ dp dm ih i j
theorem actual_curvature_blowup {R:ℝ}(hr:0<R)(i j:Fin 3):
    Tendsto (fun y:ℝ↦y*curvature R y i j) (𝓝[>] 0) (𝓝 (-1/2)) ∧
    Tendsto (fun y:ℝ↦curvature R y i j) (𝓝[>] 0) atBot:=by
  have e:(fun y:ℝ↦curvature R y i j)=ᶠ[𝓝[>] 0] Ksection R:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using actual_section hr hy i j
  exact ⟨(gray_curvature_limit hr).1.congr' (Filter.EventuallyEq.rfl.mul e.symm),
         (gray_curvature_limit hr).2.congr' e.symm⟩
#print axioms axis_original_inverse
#print axioms actual_curvature_blowup
end AdS5CFT4.Moduli.LLM.Gray
