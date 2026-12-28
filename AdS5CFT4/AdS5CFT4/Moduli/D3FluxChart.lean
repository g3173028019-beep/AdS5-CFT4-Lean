import AdS5CFT4.Moduli.D3RRBianchi
import AdS5CFT4.Moduli.D3ThroatFrames

/-! Check the round S⁵ stereographic metric and volume densities from
actual Cartesian derivatives, not a postulated angular volume element. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.RR
open Real Matrix BigOperators
def δdot (x y:FChart) := ∑i,x i*y i
def den (y:FChart):ℝ := 1+δdot y y
theorem den_pos (y:FChart):0<den y := by
  have h:0≤∑i,y i*y i := Finset.sum_nonneg fun i _↦mul_self_nonneg (y i)
  unfold den δdot; linarith
theorem dot_symmetric (x y:FChart):δdot x y=δdot y x := by simp [δdot,mul_comm]
theorem dot_derivative {x y:ℝ→FChart} {u v:FChart} {t:ℝ} (dx:HasDerivAt x u t) (dy:HasDerivAt y v t):
    HasDerivAt (fun s↦δdot (x s) (y s)) (δdot u (y t)+δdot (x t) v) t := by
  unfold δdot; rw [←Finset.sum_add_distrib]; exact HasDerivAt.fun_sum fun i _↦
    (hasDerivAt_pi.mp dx i).fun_mul (hasDerivAt_pi.mp dy i)

/-- Last coordinate is the direction of projection; its sign sets the
orientation of this angular chart. -/
def stereo (y:FChart) : ℝ×FChart := (1-2/den y,fun i↦2*y i/den y)
def sVel (y u:FChart) : ℝ×FChart :=
  (4*δdot y u/(den y)^2,(2/den y) • u-(4*δdot y u/(den y)^2) • y)
def ep (p q:ℝ×FChart) := p.1*q.1+δdot p.2 q.2

theorem dstereo {y:ℝ→FChart} {u:FChart} {t:ℝ} (dy:HasDerivAt y u t) :
    HasDerivAt (fun s↦stereo (y s)) (sVel (y t) u) t := by
  have dD : HasDerivAt (fun s↦den (y s)) (2*δdot (y t) u) t := by
    convert (dot_derivative dy dy).const_add 1 using 1
    · rfl
    · rw [dot_symmetric u]; ring
  have nz := (den_pos (y t)).ne'
  apply HasDerivAt.prodMk
  · convert (hasDerivAt_const t (1:ℝ)).fun_sub ((hasDerivAt_const t (2:ℝ)).div dD nz) using 1
    simp [sVel]; ring
  · apply hasDerivAt_pi.mpr; intro i
    convert (((hasDerivAt_pi.mp dy i).const_mul 2).div dD nz) using 1
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; field_simp; ring

theorem stereo_unit (y:FChart) : ep (stereo y) (stereo y)=1 := by
  have e : δdot (stereo y).2 (stereo y).2=(4/den y^2)*δdot y y := by
    simp only [δdot,stereo,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [ep,e]; simp only [stereo]; have h:=den_pos y
  field_simp; rw [den]; ring

theorem stereo_metric (y u v:FChart) :
    ep (sVel y u) (sVel y v)=(2/den y)^2*δdot u v := by
  have sub (a b c:FChart):δdot a (b-c)=δdot a b-δdot a c := by
    simp only [δdot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have sm (a b:FChart) (k:ℝ):δdot a (k • b)=k*δdot a b := by
    simp only [δdot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have subL (a b c:FChart):δdot (a-b) c=δdot a c-δdot b c := by
    rw [dot_symmetric (a-b),sub,dot_symmetric c a,dot_symmetric c b]
  have smL (a b:FChart) (k:ℝ):δdot (k • a) b=k*δdot a b := by
    rw [dot_symmetric (k • a),sm,dot_symmetric b]
  simp only [ep,sVel,sub,sm,subL,smL]; rw [dot_symmetric u y]; have h:=den_pos y
  field_simp; simp only [den]; ring

def coordE (i:Fin 5):FChart := fun j↦if i=j then 1 else 0
theorem coord_orth (i j:Fin 5):δdot (coordE i) (coordE j)=if i=j then 1 else 0 := by
  simp only [δdot,coordE,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp [eq_comm]

def sphereChartGram (L:ℝ) (y:FChart):Matrix (Fin 5) (Fin 5) ℝ :=
  of fun i j↦L^2*ep (sVel y (coordE i)) (sVel y (coordE j))
theorem stereographic_volume {L:ℝ} (hL:0<L) (y:FChart) :
    Real.sqrt (sphereChartGram L y).det=stereographicDensity L y := by
  have gm:sphereChartGram L y=((2*L/den y)^2) • (1:Matrix (Fin 5) (Fin 5) ℝ) := by
    ext i j; simp [sphereChartGram,stereo_metric,coord_orth,Matrix.one_apply,smul_eq_mul]
    split_ifs <;> ring
  rw [gm,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,show ((2*L/den y)^2)^5=((2*L/den y)^5)^2 by ring,
    Real.sqrt_sq (by have := den_pos y; positivity)]
  simp [stereographicDensity,den,δdot,sq]

#print axioms dstereo
#print axioms stereographic_volume
end AdS5CFT4.Moduli.IIB.RR
