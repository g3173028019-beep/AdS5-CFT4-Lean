import AdS5CFT4.Localization.MaximalGiantCartesian
/-! # Regular WZ gauge and the maximal giant's actual quadratic action
In a punctured polar chart the RR potential contributes s² φdot,
s=1−|z|². Remove the local total derivative φdot; the remaining
potential is the regular polynomial −(2−|z|²)(x vy−y vx). This gauge
choice shifts the canonical angular charge by 1 in units of N,
and does not change the physical energy. The D3 WZ normalization
and orientation are the supplied classical five-form convention.
Now compute the true second variation of the finite Cartesian
DBI+WZ action using derivative in the common scaling ε².
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.MaximalGiantLimit
open MaximalGiantCartesian

def regularWZ(x y vx vy:ℝ):ℝ:= -(2-square x y)*angular x y vx vy
def regularL(x y vx vy:ℝ):ℝ:=regularDBI x y vx vy+regularWZ x y vx vy
theorem local_gauge{x y:ℝ}(Z:square x y≠0)(vx vy:ℝ):
    (radiusSq x y)^2*(angular x y vx vy/square x y)-
      angular x y vx vy/square x y=regularWZ x y vx vy:=by
  unfold radiusSq regularWZ
  field_simp [Z]
  <;>ring

def scaled(R V D J t:ℝ):ℝ:=
  -(1-t*R)*sqrt (1-t*R)*sqrt (1-t*V-t^2*D^2/(1-t*R))-(2-t*R)*t*J
def quadratic(x y vx vy:ℝ):ℝ:=square vx vy/2+3*square x y/2-2*angular x y vx vy
theorem literal_scaling(x y vx vy ε:ℝ):
    regularL (ε*x) (ε*y) (ε*vx) (ε*vy)=
      scaled (square x y) (square vx vy) (radialDot x y vx vy) (angular x y vx vy) (ε^2):=by
  unfold regularL regularDBI regularWZ timeFactor radiusSq scaled
  simp_rw [show ∀a b:ℝ,square (ε*a) (ε*b)=ε^2*square a b by intro a b;unfold square;ring,
    show radialDot (ε*x) (ε*y) (ε*vx) (ε*vy)=ε^2*radialDot x y vx vy by unfold radialDot;ring,
    show angular (ε*x) (ε*y) (ε*vx) (ε*vy)=ε^2*angular x y vx vy by unfold angular;ring,mul_pow]
  ring

theorem scaled_zero(R V D J:ℝ):scaled R V D J 0= -1:=by simp [scaled]
theorem scaled_D(R V D J:ℝ):
    HasDerivAt (scaled R V D J) (V/2+3*R/2-2*J) 0:=by
  have I:=hasDerivAt_id' (0:ℝ)
  have S:HasDerivAt (fun t:ℝ↦1-t*R) (-R) 0:=by simpa using (I.mul_const R).const_sub 1
  have A:HasDerivAt (fun t:ℝ↦t^2*D^2/(1-t*R)) 0 0:=by
    convert (((I.pow 2).mul_const (D^2)).div S (by norm_num)) using 1
    <;>simp
  have B:HasDerivAt (fun t:ℝ↦1-t*V-t^2*D^2/(1-t*R)) (-V) 0:=by
    simpa only [Pi.sub_apply,sub_zero,one_mul] using ((I.mul_const V).const_sub 1).fun_sub A
  have S':=S.sqrt (by norm_num)
  have B':=B.sqrt (by norm_num)
  have M:=((S.neg.mul S').mul B')
  have W:=(((((I.mul_const R).const_sub 2).mul I)).mul_const J)
  have E:=M.sub W
  convert E using 1
  · rfl
  · norm_num <;> ring

theorem true_quadratic(x y vx vy:ℝ):
    Tendsto (fun ε:ℝ↦(regularL (ε*x) (ε*y) (ε*vx) (ε*vy)+1)/ε^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (quadratic x y vx vy)) :=by
  have D:=scaled_D (square x y) (square vx vy) (radialDot x y vx vy) (angular x y vx vy)
  have Q:Tendsto (fun ε:ℝ↦ε^2) (𝓝[≠] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have C:ContinuousAt (fun ε:ℝ↦ε^2) 0:=by fun_prop
      simpa using C.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε E
      exact sq_pos_of_ne_zero (by simpa using E)
  have T:=D.tendsto_slope_zero_right.comp Q
  apply T.congr
  intro ε
  simp only [Function.comp_apply,zero_add,smul_eq_mul,scaled_zero,sub_neg_eq_add,quadratic]
  rw [literal_scaling]
  ring

/-- Circular phase velocity in the genuine Cartesian chart. -/
def spinL(x y ω:ℝ):ℝ:=regularL x y (-ω*y) (ω*x)
theorem circular_reduction(x y ω:ℝ):spinL x y ω=
    -radiusSq x y*sqrt (radiusSq x y)*sqrt (1-ω^2*square x y)-
       (2-square x y)*ω*square x y:=by
  unfold spinL regularL regularDBI regularWZ timeFactor radialDot angular square
  have A:x*(-ω*y)+y*(ω*x)=0:=by ring
  rw [A,zero_pow (by norm_num:2≠0),zero_div,sub_zero]
  have B:(-ω*y)^2+(ω*x)^2=ω^2*(x^2+y^2):=by ring
  rw [B]
  ring

theorem exact_BPS_charge{x y:ℝ}(S:0<radiusSq x y):
    HasDerivAt (spinL x y) (-square x y) 1:=by
  have I:=hasDerivAt_id' (1:ℝ)
  have B:HasDerivAt (fun ω:ℝ↦1-ω^2*square x y) (-(2*square x y)) 1:=by
    convert ((I.pow 2).mul_const (square x y)).const_sub 1 using 1 <;>simp <;>ring
  have D:HasDerivAt (fun ω:ℝ↦sqrt (1-ω^2*square x y))
      (-(2*square x y)/(2*sqrt (radiusSq x y))) 1:=by
    have E:1-(1:ℝ)^2*square x y=radiusSq x y:=by simp [radiusSq]
    convert B.sqrt (show 1-(1:ℝ)^2*square x y≠0 by rw [E];exact S.ne') using 1
    rw [E]
  have W:=((I.const_mul (2-square x y)).mul_const (square x y))
  have A:=(D.const_mul (-radiusSq x y*sqrt (radiusSq x y))).sub W
  have H:HasDerivAt (fun ω:ℝ↦ -radiusSq x y*sqrt (radiusSq x y)*sqrt (1-ω^2*square x y)-
      (2-square x y)*ω*square x y) (-square x y) 1:=by
    apply A.congr_deriv
    field_simp [(sqrt_pos.mpr S).ne']
    unfold radiusSq
    <;>ring
  rw [show spinL x y=(fun ω↦ -radiusSq x y*sqrt (radiusSq x y)*sqrt (1-ω^2*square x y)-(2-square x y)*ω*square x y) by funext ω;exact circular_reduction x y ω]
  exact H

theorem exact_BPS_L{x y:ℝ}(S:0<radiusSq x y):spinL x y 1= -1:=by
  rw [circular_reduction]
  simp only [one_pow,one_mul]
  have E:sqrt (1-square x y)=sqrt (radiusSq x y):=rfl
  rw [E,show -radiusSq x y*sqrt (radiusSq x y)*sqrt (radiusSq x y)=
      -radiusSq x y*(sqrt (radiusSq x y))^2 by ring,sq_sqrt S.le]
  unfold radiusSq
  ring
theorem shifted_energy{x y:ℝ}(S:0<radiusSq x y)(N:ℝ):
    N+N*deriv (spinL x y) 1=N*(radiusSq x y) ∧
    N*(deriv (spinL x y) 1-spinL x y 1)=N*(radiusSq x y):=by
  rw [(exact_BPS_charge S).deriv,exact_BPS_L S]
  unfold radiusSq
  constructor <;>ring
#print axioms local_gauge
#print axioms true_quadratic
#print axioms exact_BPS_charge
#print axioms shifted_energy
end AdS5CFT4.Localization.MaximalGiantLimit
