import AdS5CFT4.Protected.StringPoleFullPhysical
import AdS5CFT4.Protected.GlobalCylinderAngularNorm
noncomputable section
namespace AdS5CFT4.Protected.StringPoleSO4
open Real Filter Finset MeasureTheory
open AdS5CFT4.Protected.StringPole (angularResidue crossed NonIntegral actual_angular_pole first_angular second_angular third_angular)
open AdS5CFT4.Perturbative.Sphere (reducedContinuation)
open AdS5CFT4.Protected.GlobalCylinder (gegenOne gegenOne_cont gegenOne_diagonal chartGram actual_angular_norm)
open scoped Interval Topology Classical
/-- δ=n+1, the real dimensionless pole is normalized at forward x=1. -/
def normalized(n:ℕ)(x:ℝ):ℝ:=((n:ℝ)+1)^2*angularResidue n x

theorem actual_normalized_pole(n:ℕ)(x:ℝ)(H:NonIntegral (crossed n x)):
 Tendsto (fun w:ℂ=>(((n:ℝ)+1)^2:ℂ)*(w*reducedContinuation (w-(n+1:ℕ)) (crossed n x))) (𝓝[≠] 0) (𝓝 ((normalized n x:ℝ):ℂ)):=by
 have T:=(actual_angular_pole n x H).const_mul (((n:ℝ)+1)^2:ℂ)
 simpa [normalized,Complex.ofReal_mul,Complex.ofReal_pow] using T

def zonal(l:ℕ)(x:ℝ):ℝ:=gegenOne l x/((l:ℝ)+1)
def read(l:ℕ)(f:ℝ→ℝ):ℝ:=((l:ℝ)+1)/(2*π^2)*(4*π*(∫θ in (0:ℝ)..π,f (cos θ)*gegenOne l (cos θ)*sin θ^2))
lemma zonal_cont(l:ℕ):Continuous (zonal l):= (gegenOne_cont l).div_const _
/-- Actual SO4 normalized wave, already measured physical round
S³ polar chart, not the SO9 ten-dimensional harmonic. -/
lemma read_zonal(l k:ℕ):read l (zonal k)=if k=l then 1 else 0:=by
 unfold read zonal
 have E:(∫θ in (0:ℝ)..π,gegenOne k (cos θ)/((k:ℝ)+1)*gegenOne l (cos θ)*sin θ^2)=
  1/((k:ℝ)+1)*(∫θ in (0:ℝ)..π,gegenOne k (cos θ)*gegenOne l (cos θ)*sin θ^2):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr
   intro θ _;ring
 rw [E]
 calc _=((l:ℝ)+1)/(2*π^2)/((k:ℝ)+1)*chartGram k l:=by unfold chartGram;ring
      _=_:=by
        rw [actual_angular_norm,AdS5CFT4.Moduli.Global.unit3_area]
        split_ifs with h
        · subst k;field_simp [pi_ne_zero,show (l:ℝ)+1≠0 by positivity] <;>ring
        · ring

def expansion(S:Finset ℕ)(c:ℕ→ℝ)(x:ℝ):ℝ:=∑j∈S,c j*zonal j x

theorem actual_projection(S:Finset ℕ)(c:ℕ→ℝ)(l:ℕ):read l (expansion S c)=if l∈S then c l else 0:=by
 have E:(fun θ:ℝ=>expansion S c (cos θ)*gegenOne l (cos θ)*sin θ^2)=fun θ=>∑j∈S,c j*(zonal j (cos θ)*gegenOne l (cos θ)*sin θ^2):=by
  funext θ;unfold expansion;rw [sum_mul,sum_mul];apply sum_congr rfl;intro j _;ring
 have W:read l (expansion S c)=∑j∈S,c j*read l (zonal j):=by
  unfold read;rw [E,intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul,Finset.mul_sum]
    apply sum_congr rfl;intro j _;ring
  · intro j _;apply Continuous.intervalIntegrable
    exact ((((zonal_cont j).comp continuous_cos).mul ((gegenOne_cont l).comp continuous_cos)).mul (continuous_sin.pow 2)).const_mul _
 rw [W];simp_rw [read_zonal];simp [mul_ite]

def physicalPole(n:ℕ)(α x:ℝ):ℝ:= -α^2/16*angularResidue n x
/-- E.4: P_l=2^-l C_l^(1). The orthogonality integral reads
its actual dimensionful residue (E.6). -/
def partialRes(n l:ℕ)(α:ℝ):ℝ:=(2:ℝ)^l/(2*π^2)*(4*π*(∫θ in (0:ℝ)..π,physicalPole n α (cos θ)*gegenOne l (cos θ)*sin θ^2))
/-- E.9 converts dimensionful partial residue to total reduced
squared OPE for the indicated degenerate level/spin. -/
theorem source_units(n l:ℕ){α:ℝ}(hα:α≠0):
 -(16/(2:ℝ)^l)*((n:ℝ)+1)^2/α^2*((l:ℝ)+1)*partialRes n l α=read l (normalized n):=by
 unfold partialRes read normalized physicalPole
 have A:(∫θ in (0:ℝ)..π,(-α^2/16*angularResidue n (cos θ))*gegenOne l (cos θ)*sin θ^2)=
  -α^2/16*(∫θ in (0:ℝ)..π,angularResidue n (cos θ)*gegenOne l (cos θ)*sin θ^2):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro θ _;ring
 have B:(∫θ in (0:ℝ)..π,((n:ℝ)+1)^2*angularResidue n (cos θ)*gegenOne l (cos θ)*sin θ^2)=
  ((n:ℝ)+1)^2*(∫θ in (0:ℝ)..π,angularResidue n (cos θ)*gegenOne l (cos θ)*sin θ^2):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro θ _;ring
 rw [A,B];field_simp [hα,pi_ne_zero] <;>ring

def modes:Finset ℕ:={0,2,4}
def c1(l:ℕ):ℝ:=if l=0 then 1 else 0
def c2(l:ℕ):ℝ:=if l=0 then 1/4 else if l=2 then 3/4 else 0
def c3(l:ℕ):ℝ:=if l=0 then 53/512 else if l=2 then 513/1024 else if l=4 then 405/1024 else 0
lemma first_exp:normalized 0=expansion modes c1:=by
 funext x;rw [normalized,first_angular];norm_num [expansion,modes,c1,zonal,gegenOne] <;>ring
lemma second_exp:normalized 1=expansion modes c2:=by
 funext x;rw [normalized,second_angular];norm_num [expansion,modes,c2,zonal,gegenOne] <;>ring
lemma third_exp:normalized 2=expansion modes c3:=by
 funext x;rw [normalized,third_angular];norm_num [expansion,modes,c3,zonal,gegenOne] <;>ring

theorem actual_three_levels(l:ℕ):read l (normalized 0)=c1 l∧read l (normalized 1)=c2 l∧read l (normalized 2)=c3 l:=by
 rw [first_exp,second_exp,third_exp,actual_projection,actual_projection,actual_projection]
 by_cases h:l∈modes
 · simp [h]
 · have E:l≠0∧l≠2∧l≠4:=by simpa [modes,not_or] using h
   simp [h,c1,c2,c3,E.1,E.2.1,E.2.2]
#print axioms actual_normalized_pole
#print axioms actual_projection
#print axioms source_units
#print axioms actual_three_levels
end AdS5CFT4.Protected.StringPoleSO4
