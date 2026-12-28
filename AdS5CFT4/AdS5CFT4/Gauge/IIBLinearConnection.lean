import AdS5CFT4.Gauge.IIBLinearMetricInverse
/-! The arbitrary-dimensional *actual* coordinate Levi--Civita
connection and its derivative recovered from a true differentiable
matrix metric. This is a local coordinate Palatini ingredient for
the non-maximally-symmetric IIB tensor perturbation, not a formal
Taylor coefficient declared by hand. The metric and metric first
derivative have independent genuine derivatives along a chosen line. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real Filter
open scoped Topology BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev DMat(ι:Type*):=ι→Mat ι
abbrev DDMat(ι:Type*):=ι→ι→Mat ι

def low (D:DMat ι)(a i j:ι):ℝ:=(D i a j+D j a i-D a i j)/2
def gamma (G:Mat ι)(D:DMat ι)(k i j:ι):ℝ:=∑l:ι,G⁻¹ k l*low D l i j

def invVariation (G H:Mat ι):Mat ι:= -G⁻¹*H*G⁻¹

def gammaVariation(G H:Mat ι)(D E:DMat ι)(k i j:ι):ℝ:=
  ∑l:ι,(invVariation G H k l*low D l i j+G⁻¹ k l*low E l i j)

theorem matrix_entry_jet {A:ℝ→Mat ι}{B:Mat ι}{x:ℝ}
    (h:EntryJet A B x)(i j:ι):HasDerivAt (fun t=>A t i j) (B i j) x:=h i j

theorem low_jet {D:ℝ→DMat ι}{E:DMat ι}{x:ℝ}
    (h:∀a,EntryJet (fun t=>D t a) (E a) x)(a i j:ι):
    HasDerivAt (fun t=>low (D t) a i j) (low E a i j) x:=by
  exact (((matrix_entry_jet (h i) a j).fun_add (matrix_entry_jet (h j) a i)).fun_sub
    (matrix_entry_jet (h a) i j)).div_const 2

theorem actual_christoffel_variation {G:ℝ→Mat ι}{H:Mat ι}{D:ℝ→DMat ι}{E:DMat ι}{x:ℝ}
    (h:EntryJet G H x)(hn:(G x).det≠0)
    (d:∀a,EntryJet (fun t=>D t a) (E a) x)(k i j:ι):
    HasDerivAt (fun t=>gamma (G t) (D t) k i j) (gammaVariation (G x) H (D x) E k i j) x:=by
  have A:=actual_inverse_derivative h hn
  unfold gamma gammaVariation invVariation
  exact HasDerivAt.fun_sum (fun l _=>(matrix_entry_jet A k l).fun_mul (low_jet d l i j))

abbrev Coord(ι:Type*):=ι→ℝ
def shift (x:Coord ι)(a:ι)(t:ℝ):Coord ι:=fun i=>x i+(if i=a then t else 0)
@[simp] theorem shift0(x:Coord ι)(a:ι):shift x a 0=x:=by funext i;simp [shift]
def metricPart(g:Coord ι→Mat ι)(x:Coord ι)(a:ι):Mat ι:=fun i j=>deriv (fun t=>g (shift x a t) i j) 0
def metricSecond(g:Coord ι→Mat ι)(x:Coord ι)(a b:ι):Mat ι:=
  fun i j=>deriv (fun t=>metricPart g (shift x a t) b i j) 0
def actualGamma (g:Coord ι→Mat ι)(x:Coord ι)(k i j:ι):ℝ:=gamma (g x) (metricPart g x) k i j
def actualGammaPart(g:Coord ι→Mat ι)(x:Coord ι)(a k i j:ι):ℝ:=
  deriv (fun t=>actualGamma g (shift x a t) k i j) 0

def gammaPart(G:Mat ι)(D:DMat ι)(E:DDMat ι)(a k i j:ι):ℝ:=
  gammaVariation G (D a) D (E a) k i j

theorem actual_coordinate_gamma_part(g:Coord ι→Mat ι)(x:Coord ι)(a k i j:ι)
    (h:∀i j,DifferentiableAt ℝ (fun t=>g (shift x a t) i j) 0)(hn:(g x).det≠0)
    (d:∀b i j,DifferentiableAt ℝ (fun t=>metricPart g (shift x a t) b i j) 0):
    actualGammaPart g x a k i j=gammaPart (g x) (metricPart g x) (metricSecond g x) a k i j:=by
  have P:EntryJet (fun t=>g (shift x a t)) (metricPart g x a) 0:=fun i j=>(h i j).hasDerivAt
  have Q(b:ι):EntryJet (fun t=>metricPart g (shift x a t) b) (metricSecond g x a b) 0:=fun i j=>(d b i j).hasDerivAt
  have T:=actual_christoffel_variation P (by simpa using hn) Q k i j
  rw [shift0] at T
  exact T.deriv

def ricciJet(G:Mat ι)(D:DMat ι)(E:DDMat ι)(i j:ι):ℝ:=
  (∑k:ι,(gammaPart G D E k k i j-gammaPart G D E j k i k))+
    ∑k:ι,∑l:ι,(gamma G D k k l*gamma G D l i j-gamma G D k j l*gamma G D l i k)

def coordinateRicci(g:Coord ι→Mat ι)(x:Coord ι)(i j:ι):ℝ:=
  (∑k:ι,(actualGammaPart g x k k i j-actualGammaPart g x j k i k))+
    ∑k:ι,∑l:ι,(actualGamma g x k k l*actualGamma g x l i j-
      actualGamma g x k j l*actualGamma g x l i k)

theorem actual_Ricci_jet(g:Coord ι→Mat ι)(x:Coord ι)(i j:ι)
    (h:∀a i j,DifferentiableAt ℝ (fun t=>g (shift x a t) i j) 0)(hn:(g x).det≠0)
    (d:∀a b i j,DifferentiableAt ℝ (fun t=>metricPart g (shift x a t) b i j) 0):
    coordinateRicci g x i j=ricciJet (g x) (metricPart g x) (metricSecond g x) i j:=by
  unfold coordinateRicci ricciJet actualGamma
  simp_rw [actual_coordinate_gamma_part g x _ _ _ _ (h _) hn (d _)]

#print axioms actual_christoffel_variation
#print axioms actual_coordinate_gamma_part
#print axioms actual_Ricci_jet
end AdS5CFT4.Gauge.IIBLinear
