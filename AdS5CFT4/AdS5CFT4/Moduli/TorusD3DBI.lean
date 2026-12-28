import AdS5CFT4.Moduli.TorusCenterAction
import AdS5CFT4.Moduli.D3BIonFluxDictionary
import AdS5CFT4.Moduli.CoulombRProbe

/-! Independent Euclidean D3 worldvolume test on a unit flat four-torus.
The constant real Abelian flux has two actual orthogonal magnetic
blocks. The exact positive Born–Infeld determinant proves a bound
that saturates on self-dual or anti-self-dual flux, no derivative
expansion required. A finite collection is a sum of independent
commuting D3 probes, not an assumed non-Abelian DBI completion. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusD3
open Matrix Real Finset
open scoped BigOperators
open TorusCenter
open D3BIon (radialF mu3 tension3_pos)
open Probe4 (tension3)

def fluxMatrix(m n:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  radialF (2*π*m) (2*π*n)

def scaledFlux (α m:ℝ):ℝ:=stringScale α*(2*π*m)
def euclideanDBI (α m n:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  1+stringScale α • fluxMatrix m n

theorem measured_flux_matrix {N:ℕ}(u v:Charges N)(x:X)(a:Fin N):
    (fun μ ν=>((F u v x μ ν) a a).re)=fluxMatrix (u a) (v a):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actual_curvature,derivative,diagCharge,Matrix.smul_apply,
     Complex.real_smul,fluxMatrix,radialF,Complex.mul_re]

theorem DBI_actual_matrix (α m n:ℝ):
    euclideanDBI α m n=!![1,scaledFlux α m,0,0;
      -scaledFlux α m,1,0,0;0,0,1,scaledFlux α n;0,0,-scaledFlux α n,1]:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanDBI,fluxMatrix,radialF,scaledFlux,Matrix.add_apply,
      Matrix.one_apply,Matrix.smul_apply] <;>ring

theorem actual_DBI_det (α m n:ℝ):
    (euclideanDBI α m n).det=(1+scaledFlux α m^2)*(1+scaledFlux α n^2):=by
  rw [DBI_actual_matrix,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove,Fin.succ]
  ring

theorem det_bound (b c:ℝ):
    1+|b*c|≤sqrt ((1+b^2)*(1+c^2)):=by
  have I:0≤(1:ℝ)+|b*c|:=by positivity
  apply (sq_le_sq₀ I (sqrt_nonneg _)).mp
  rw [sq_sqrt (by positivity)]
  have E:|b*c|^2=b^2*c^2:=by rw [sq_abs,mul_pow]
  have B:|b|^2=b^2:=sq_abs _
  have C:|c|^2=c^2:=sq_abs _
  have H:=sq_nonneg (|b|-|c|)
  rw [abs_mul] at E
  rw [abs_mul]
  nlinarith only [H,B,C,E]

theorem det_same_abs {b c:ℝ}(h:|b|=|c|):
    sqrt ((1+b^2)*(1+c^2))-1=|b*c|:=by
  have E:b^2=c^2:=by rw [←sq_abs b,←sq_abs c,h]
  rw [←E,←pow_two,sqrt_sq (by positivity : 0≤1+b^2),abs_mul,←h]
  rw [←sq_abs b];ring

def excess (gs α m n:ℝ):ℝ:=tension3 gs α*(sqrt (euclideanDBI α m n).det-1)

theorem actual_excess_bound {gs α:ℝ}(gp:0<gs)(ap:0<α)(m n:ℝ):
    tension3 gs α*|scaledFlux α m*scaledFlux α n|≤excess gs α m n:=by
  unfold excess
  rw [actual_DBI_det]
  exact mul_le_mul_of_nonneg_left (by
    have h:=det_bound (scaledFlux α m) (scaledFlux α n)
    linarith) (tension3_pos gp ap).le

theorem exact_selfdual_excess {gs α:ℝ}(gp:0<gs)(ap:0<α)(m:ℝ):
    excess gs α m m=4*π^2*m^2/(2*π*gs):=by
  unfold excess
  rw [actual_DBI_det,det_same_abs rfl,abs_of_nonneg (mul_self_nonneg _)]
  unfold scaledFlux tension3 stringScale
  field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring

def collectionExcess {N:ℕ}(gs α:ℝ)(m n:Charges N):ℝ:=∑a,excess gs α (m a) (n a)

theorem actual_selfdual_SYM_match {N:ℕ}{gs α g:ℝ}(gp:0<gs)(ap:0<α)
    (hg:g^2=2*π*gs)(m:Charges N):
    collectionExcess gs α m m=YMAction g m m:=by
  rw [original_YM_action,hg]
  unfold collectionExcess chargePair
  simp_rw [exact_selfdual_excess gp ap]
  rw [show 2*π^2/(2*π*gs)*((∑a:Fin N,m a*m a)+(∑a:Fin N,m a*m a))=
      (4*π^2/(2*π*gs))*(∑a:Fin N,m a*m a) by ring,mul_sum]
  apply sum_congr rfl
  intro a _
  ring

#print axioms measured_flux_matrix
#print axioms actual_DBI_det
#print axioms actual_excess_bound
#print axioms exact_selfdual_excess
#print axioms actual_selfdual_SYM_match
end AdS5CFT4.Moduli.TorusD3
