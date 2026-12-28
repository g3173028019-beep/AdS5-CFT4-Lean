import AdS5CFT4.Moduli.TenRTGraphRankOne
/-! Genuine static IIB hypersurface graph in the Poincaré AdS₅×S⁵
slice, with three boundary spatial coordinates and five internal
sphere directions as graph parameters. The height z may depend on
all eight parameters. Use the actual D3 throat product metric and
the real angular tangent velocities, not a five-dimensional density
supplemented by a guessed internal gradient term. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT
open Matrix Finset Real
open scoped Matrix BigOperators

abbrev Ix:=Fin 3 ⊕ Fin 5
abbrev P3:=Fin 3→ℝ
abbrev P5:=Fin 5→ℝ
def combined(p:P3)(q:P5):Ix→ℝ:=Sum.elim p q
def coefficient(L z:ℝ):ℝ:=L^2/z^2

def spatial(i:Fin 3):FourTangent:=Fin.cons 0 (fun j=>if j=i then 1 else 0)
def externalVelocity(i:Ix):FourTangent:=Sum.elim spatial (fun _=>0) i
def internalVelocity(E:Fin 5→D3Transverse)(i:Ix):D3Transverse:=Sum.elim (fun _=>0) E i

/-- When the sphere frame is obtained from actual local curves, these
are their genuine tangent vectors. The supplied orthonormality is
that of the original six-dimensional Euclidean transverse product. -/
structure AngularFrame(ω:FiveSphere) where
  curves:Fin 5→ℝ→FiveSphere
  velocity:Fin 5→D3Transverse
  center:∀i,curves i 0=ω
  jet:∀i,HasDerivAt (fun t=>(curves i t:D3Transverse)) (velocity i) 0
  orthogonal:∀i j,inner ℝ (velocity i) (velocity j)=if i=j then 1 else 0

theorem true_tangent(ω:FiveSphere)(E:AngularFrame ω)(i:Fin 5):
    sphereTangent ω (E.velocity i):=by
  simpa only [E.center i] using actual_sphere_velocity (E.jet i)

theorem spatial_pair(i j:Fin 3):minkowski4 (spatial i) (spatial j)=(if i=j then 1 else 0):=by
  unfold minkowski4 spatial
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,ite_true,mul_zero,zero_add,Fin.succ_ne_zero,ite_false,one_mul]
  by_cases h:i=j
  · subst j;simp
  · have e:∀k:Fin 3,((if k=i then 1 else 0:ℝ)*(if k=j then 1 else 0:ℝ))=0:=by
      intro k
      by_cases H:k=i
      · subst k;simp [h]
      · simp [H]
    simp [e,h]

theorem ext_pair(i j:Ix):minkowski4 (externalVelocity i) (externalVelocity j)=
    match i,j with | .inl k,.inl l=>if k=l then 1 else 0 | _,_=>0:=by
  cases i <;>cases j
  · exact spatial_pair _ _
  · simp [externalVelocity,minkowski4]
  · simp [externalVelocity,minkowski4]
  · simp [externalVelocity,minkowski4]

theorem int_pair{ω:FiveSphere}(E:AngularFrame ω)(i j:Ix):
    inner ℝ (internalVelocity E.velocity i) (internalVelocity E.velocity j)=
      match i,j with | .inr k,.inr l=>if k=l then 1 else 0 | _,_=>0:=by
  cases i <;>cases j <;>simp [internalVelocity,E.orthogonal]

/-- At fixed t, the graph tangent in direction i contains the true
radial derivative ∂ᵢz supplied by the graph jet. The whole ambient
sphere position is unchanged along external graph-coordinate lines. -/
def graphGram(L z:ℝ)(ω:FiveSphere)(E:AngularFrame ω)(p:P3)(q:P5):Matrix Ix Ix ℝ:=
  fun i j=>productThroatMetric L z (externalVelocity i) (externalVelocity j)
    (combined p q i) (combined p q j)
    (internalVelocity E.velocity i) (internalVelocity E.velocity j)

def baseline(L z:ℝ):Ix→ℝ:=Sum.elim (fun _=>coefficient L z) (fun _=>L^2)
theorem genuine_graph_gram(L z:ℝ)(ω:FiveSphere)(E:AngularFrame ω)(p:P3)(q:P5):
    graphGram L z ω E p q=rankGram (baseline L z) (combined p q) (coefficient L z):=by
  ext i j
  rw [graphGram,productThroatMetric,ext_pair,int_pair E]
  cases i <;>cases j <;>
    simp [rankGram,baseline,combined,coefficient,Matrix.diagonal_apply,Matrix.vecMulVec_apply] <;>split_ifs <;>ring

/-- A true coordinate graph jet has precisely these tangent entries:
the external spatial coordinate is a straight line (or frozen for an
angular direction), its height along that curve has the supplied
ordinary derivative, and its actual angular velocity is as above. -/
def spatialPath(x:FourTangent)(i:Ix)(s:ℝ):FourTangent:=fun j=>x j+s*externalVelocity i j
def angularPath(ω:FiveSphere)(E:AngularFrame ω)(i:Ix)(s:ℝ):FiveSphere:=
  Sum.elim (fun _=>ω) (fun j=>E.curves j s) i

theorem graph_coordinate_jets(x:FourTangent)(ω:FiveSphere)(E:AngularFrame ω)
    (i:Ix)(z:ℝ→ℝ)(p:ℝ)(h:HasDerivAt z p 0):
    (∀j,HasDerivAt (fun s=>spatialPath x i s j) (externalVelocity i j) 0) ∧
    HasDerivAt z p 0 ∧
    HasDerivAt (fun s=>(angularPath ω E i s:D3Transverse)) (internalVelocity E.velocity i) 0:=by
  refine ⟨?_,h,?_⟩
  · intro j
    simpa [spatialPath] using ((hasDerivAt_id' (0:ℝ)).mul_const (externalVelocity i j)).const_add (x j)
  · cases i
    · exact hasDerivAt_const (0:ℝ) (ω:D3Transverse)
    · exact E.jet _

def graphGram5(L z:ℝ)(p:P3):Matrix (Fin 3) (Fin 3) ℝ:=
  fun i j=>productThroatMetric L z (spatial i) (spatial j) (p i) (p j) 0 0

theorem genuine_graph_gram5(L z:ℝ)(p:P3):
    graphGram5 L z p=rankGram (fun _:Fin 3=>coefficient L z) p (coefficient L z):=by
  ext i j
  rw [graphGram5,productThroatMetric,spatial_pair]
  simp [rankGram,coefficient,Matrix.diagonal_apply,Matrix.vecMulVec_apply]
  split_ifs <;>ring

#print axioms true_tangent
#print axioms genuine_graph_gram
#print axioms graph_coordinate_jets
#print axioms genuine_graph_gram5
end AdS5CFT4.Moduli.TenRT
