import AdS5CFT4.Localization.SurfaceProbe
/-! # Actual bending of the zero-residue D3 surface and DBI Hessian
The flat half-BPS D3 extends along (x₀,x₁,z,ψ); the fixed internal
great circle is retained. A single transverse external shape y=εF
is allowed, independent of ψ. For the given Poincare background
both C₄ pullbacks vanish on this turning-internal-circle graph; no
worldvolume field strength is inserted. The transverse displacement
source is the physical shape y rather than the canonically rescaled
bulk scalar. The graph tangent and the actual 3×3 induced metric
determinant are computed before taking the amplitude Hessian.
-/
open Real Matrix
noncomputable section
namespace AdS5CFT4.Localization.SurfaceDisplacementGraph
def proj(v:Fin 4→ℝ):Fin 3→ℝ:=![v 0,v 1,v 2]
def point(ε:ℝ)(F:(Fin 3→ℝ)→ℝ)(v:Fin 4→ℝ):Fin 7→ℝ:=
  ![v 0,v 1,ε*F (proj v),0,v 2,cos (v 3),sin (v 3)]
def vel(ε d:ℝ)(v h:Fin 4→ℝ):Fin 7→ℝ:=
  ![h 0,h 1,ε*d,0,h 2,-sin (v 3)*h 3,cos (v 3)*h 3]
theorem tangent(ε d:ℝ)(F:(Fin 3→ℝ)→ℝ)(v h:Fin 4→ℝ)
    (D:HasDerivAt (fun t:ℝ ↦F (proj (fun j ↦v j+t*h j))) d 0)(i:Fin 7):
    HasDerivAt (fun t:ℝ ↦point ε F (fun j ↦v j+t*h j) i) (vel ε d v h i) 0:=by
  have H(j:Fin 4):HasDerivAt (fun t:ℝ ↦v j+t*h j) (h j) 0:=by simpa using
    (((hasDerivAt_id' (0:ℝ)).mul_const (h j)).const_add (v j))
  fin_cases i
  · exact H 0
  · exact H 1
  · exact D.const_mul ε
  · exact hasDerivAt_const _ _
  · exact H 2
  · convert (H 3).cos using 1 <;>simp [point,vel] <;>ring
  · convert (H 3).sin using 1 <;>simp [point,vel]
theorem induced(ε dh dk:ℝ)(F:(Fin 3→ℝ)→ℝ)(v h k:Fin 4→ℝ):
    SurfaceProbe.metric (point ε F v 4) (vel ε dh v h) (vel ε dk v k)=
      (h 0*k 0+h 1*k 1+h 2*k 2+ε^2*dh*dk)/(v 2)^2+h 3*k 3:=by
  simp only [SurfaceProbe.metric,point,vel,Matrix.cons_val,mul_zero,zero_mul,add_zero]
  have S:=sin_sq_add_cos_sq (v 3)
  linear_combination h 3*k 3*S
def G(p:Fin 3→ℝ):ℝ:=p 0^2+p 1^2+p 2^2
def gram(ε z:ℝ)(p:Fin 3→ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j ↦((if i=j then 1 else 0)+ε^2*p i*p j)/z^2
def extBasis(i:Fin 3):Fin 4→ℝ:= ![if i=0 then 1 else 0,if i=1 then 1 else 0,if i=2 then 1 else 0,0]
theorem actual_gram(ε:ℝ)(F:(Fin 3→ℝ)→ℝ)(v:Fin 4→ℝ)(p:Fin 3→ℝ)(i j:Fin 3):
    SurfaceProbe.metric (point ε F v 4) (vel ε (p i) v (extBasis i)) (vel ε (p j) v (extBasis j))=
      gram ε (v 2) p i j:=by
  rw [induced]
  fin_cases i <;>fin_cases j <;>norm_num [gram,extBasis,Matrix.cons_val]
theorem circle_orthogonal(ε:ℝ)(F:(Fin 3→ℝ)→ℝ)(v:Fin 4→ℝ)(p:Fin 3→ℝ)(i:Fin 3):
    SurfaceProbe.metric (point ε F v 4) (vel ε (p i) v (extBasis i)) (vel ε 0 v ![0,0,0,1])=0 ∧
    SurfaceProbe.metric (point ε F v 4) (vel ε 0 v ![0,0,0,1]) (vel ε 0 v ![0,0,0,1])=1:=by
  rw [induced,induced]
  simp [extBasis,Matrix.cons_val]
theorem det_graph(ε:ℝ)(p:Fin 3→ℝ){z:ℝ}(Z:z≠0):
    (gram ε z p).det=(1+ε^2*G p)/z^6:=by
  rw [Matrix.det_fin_three]
  norm_num [gram]
  unfold G
  field_simp [Z] <;>ring
def area(ε z:ℝ)(p:Fin 3→ℝ):ℝ:=sqrt ((gram ε z p).det)
theorem area_exact(ε:ℝ)(p:Fin 3→ℝ){z:ℝ}(Z:0 < z):
    area ε z p=sqrt (1+ε^2*G p)/z^3:=by
  unfold area
  rw [det_graph ε p Z.ne',show z^6=(z^3)^2 by ring,sqrt_div (by unfold G;positivity),sqrt_sq (by positivity)]
def amplitude(g ε:ℝ):ℝ:=sqrt (1+ε^2*g)
def ampDer(g ε:ℝ):ℝ:=g*ε/sqrt (1+ε^2*g)
theorem first_D {g:ℝ}(H:0 ≤ g)(ε:ℝ):HasDerivAt (amplitude g) (ampDer g ε) ε:=by
  have Q:0 < 1+ε^2*g:=by positivity
  unfold amplitude ampDer
  convert ((((hasDerivAt_id ε).pow 2).mul_const g).const_add 1).sqrt Q.ne' using 1
  · funext t;simp [Pi.pow_apply,id_eq,mul_comm]
  · simp only [Pi.pow_apply,id_eq,mul_one];field_simp [(sqrt_pos.mpr Q).ne'] <;>ring
theorem amp_Hessian {g:ℝ}(H:0 ≤ g):HasDerivAt (deriv (amplitude g)) g 0:=by
  have E:deriv (amplitude g)=ampDer g:=funext fun t ↦(first_D H t).deriv
  rw [E]
  have S:HasDerivAt (fun ε:ℝ ↦1+ε^2*g) 0 0:=by
    convert (((hasDerivAt_id (0:ℝ)).pow 2).mul_const g).const_add 1 using 1 <;>simp [id_eq]
  unfold ampDer
  convert (((hasDerivAt_id (0:ℝ)).const_mul g).fun_div (S.sqrt (by norm_num)) (by norm_num)) using 1
  · rfl
  · have J:(1:ℝ)+0^2*g=1:=by ring
    rw [J,sqrt_one]
    norm_num [id_eq]
theorem DBI_Hessian(T:ℝ)(p:Fin 3→ℝ){z:ℝ}(Z:0 < z):
    deriv (deriv (fun ε:ℝ ↦T*area ε z p)) 0=T*G p/z^3:=by
  have F:(fun ε:ℝ ↦T*area ε z p)=fun ε ↦(T/z^3)*amplitude (G p) ε:=by
    funext ε;rw [area_exact ε p Z];unfold amplitude;ring
  rw [F]
  have H:0 ≤ G p:=by unfold G;positivity
  have D:deriv (fun ε ↦(T/z^3)*amplitude (G p) ε)=fun ε ↦(T/z^3)*deriv (amplitude (G p)) ε:=by
    funext ε
    rw [((first_D H ε).const_mul (T/z^3)).deriv,(first_D H ε).deriv]
  rw [D,((amp_Hessian H).const_mul (T/z^3)).deriv];ring
#print axioms tangent
#print axioms det_graph
#print axioms DBI_Hessian
end AdS5CFT4.Localization.SurfaceDisplacementGraph
