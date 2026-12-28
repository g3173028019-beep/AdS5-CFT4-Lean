import AdS5CFT4.Gauge.BulkSoundMaster

/-! # Direct radial ADM Einstein equations of the D3 sound perturbation
Dimensionless gauge ds²=(-fdt²+dz²+dx²+dy²)/u+du²/(u²f), times L²/4.
Thus the curvature equation in these units is R_AB+g_AB=0. Let B=N⁻²=u²f
and U_ab=γ'_ab/2. The exact radial lapse/zero-shift Gauss–Codazzi equations
are R_ab=Ric(γ)_ab-BU'_ab-(B'/2)U_ab-B tr(U)U_ab+2B(Uγ⁻¹U)_ab and
R_ua=∇_b U^b_a-∂_a tr(U). We expand their actual metric perturbation.
This is independent of quoting an already-decoupled sound equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex BulkSound
inductive Ix | t | z | x | y deriving DecidableEq
open Ix
def sum4 (v:Ix→ℂ) := v t+v z+v x+v y
structure SJet where
  tt : ℂ
  tz : ℂ
  zz : ℂ
  aa : ℂ

def amp (s:SJet) : Ix→Ix→ℂ
  | .t,.t =>s.tt | .t,.z | .z,.t=>s.tz | .z,.z=>s.zz
  | .x,.x | .y,.y=>s.aa/2 | _,_=>0
def cov (u:ℂ) : Ix→ℂ | .t=> -f u/u | _=>1/u
def vi (u:ℂ) : Ix→ℂ | .t=> -u/f u | _=>u
def U (u:ℂ) : Ix→ℂ | .t=>(1/u^2+1)/2 | _ => -1/(2*u^2)
def H (u:ℂ) (s:SJet) (a b:Ix) := (if a=t ∧ b=t then f u/u else 1/u)*amp s a b
def H1 (u:ℂ) (s d:SJet) (a b:Ix) := (if a=t ∧ b=t then -1/u^2-1 else -1/u^2)*amp s a b+H u d a b
def H2 (u:ℂ) (s d e:SJet) (a b:Ix) := 2/u^3*amp s a b+
  2*(if a=t ∧ b=t then -1/u^2-1 else -1/u^2)*amp d a b+H u e a b
def freq (w q:ℂ) : Ix→ℂ | .t=> -I*w | .z=>I*q | _=>0
def kU (u:ℂ) (a:Ix) := vi u a*U u a
def traceU (u:ℂ) := sum4 (kU u)
def varTr (u:ℂ) (s d:SJet) := sum4 fun a=>vi u a*H1 u s d a a/2-vi u a^2*H u s a a*U u a

/-- Linearized intrinsic Ricci of each flat u-slice. The repeated transverse
metric source is h_aa/2 per direction, so both transverse directions are summed. -/
def intrinsic (w q u:ℂ) (s:SJet) (a b:Ix) := (sum4 fun v=>vi u v*
  (freq w q v*freq w q a*H u s v b+freq w q v*freq w q b*H u s v a-
    (freq w q v)^2*H u s a b-freq w q a*freq w q b*H u s v v))/2

def ein (w q u:ℂ) (s d e:SJet) (a b:Ix) :=
  let B:=u^2*f u
  let Bd:=2*u-4*u^3
  intrinsic w q u s a b-B*H2 u s d e a b/2-(Bd/4+B*traceU u/2)*H1 u s d a b-
  B*varTr u s d*(if a=b then U u a else 0)+B*(kU u a+kU u b)*H1 u s d a b-
    2*B*kU u a*kU u b*H u s a b+H u s a b

/-- Momentum constraints, including both δΓ terms of the divergence of
the mixed U tensor (the background U^t_t and U^x_x are not equal). -/
def constraint (w q u:ℂ) (s d:SJet) (a:Ix) :=
  (sum4 fun b=>freq w q b*(vi u b*H1 u s d b a/2-vi u b*vi u a*H u s b a*U u a)+
    vi u b*freq w q a*H u s b b/2*(kU u a-kU u b))-freq w q a*varTr u s d

def E00 (w q u:ℂ) (s d e:SJet) := -u*(f u)^2*e.tt/2+
  f u*(1+u^2)*(3*d.tt-d.zz-d.aa)/4+q^2*f u*s.tt/2+q*w*s.tz+w^2*(s.zz+s.aa)/2
def E01 (w q u:ℂ) (s d e:SJet) := -u*f u*e.tz/2+f u*d.tz/2-q*w*s.aa/2
def E11 (w q u:ℂ) (s d e:SJet) := -u*f u*e.zz/2-f u*d.tt/4+(u^2+3)*d.zz/4+f u*d.aa/4-
  q^2*s.tt/2-q*w*s.tz/f u-w^2*s.zz/(2*f u)+q^2*s.aa/2
def E22 (w q u:ℂ) (s d e:SJet) := -u*f u*e.aa/4-f u*d.tt/4+f u*d.zz/4+d.aa/2+
  (q^2*f u-w^2)*s.aa/(4*f u)
def E0r (w q u:ℂ) (s d:SJet) := I*(q*d.tz/2+w*(d.zz+d.aa)/2+q*u*s.tz/f u+u*w*(s.zz+s.aa)/(2*f u))
def E1r (w q u:ℂ) (s d:SJet) := I*(q*d.tt/2+w*d.tz/(2*f u)-q*d.aa/2-q*u*s.tt/(2*f u))

local macro "physical_row" : tactic => `(tactic|
  (simp [ein,constraint,intrinsic,sum4,kU,traceU,varTr,vi,U,H2,H1,H,amp,freq,E00,E01,E11,E22,E0r,E1r] <;>
   field_simp [*] <;> unfold f <;> ring_nf <;> simp only [I_sq] <;> ring))

theorem tt_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    ein w q u s d e t t=E00 w q u s d e := by physical_row
theorem tz_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    ein w q u s d e t z=E01 w q u s d e := by physical_row
theorem zz_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    ein w q u s d e z z=E11 w q u s d e := by physical_row
theorem xx_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    ein w q u s d e x x=E22 w q u s d e := by physical_row
theorem tr_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d:SJet) :
    constraint w q u s d t=E0r w q u s d := by physical_row
theorem zr_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d:SJet) :
    constraint w q u s d z=E1r w q u s d := by physical_row

#print axioms tt_row
#print axioms zz_row
#print axioms tr_row
end AdS5CFT4.Gauge.BulkSound.Raw
