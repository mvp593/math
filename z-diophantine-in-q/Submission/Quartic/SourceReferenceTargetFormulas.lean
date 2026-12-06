/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceExpr
import Quartic.SourceReferenceCertificateData

/-! These expressions are written from the v27 manuscript, independently of
its expanded certificate. In particular, the source-specific constant `g`
denominator is represented by its rationalized inverse. -/
namespace Quartic.SourceReferenceReflection

abbrev C (a b : ℚ) : Expr := .const ⟨a, b⟩
private abbrev d : Expr := C 11 (-6)
private abbrev a : Expr := C (57/8) (-7/2)
private abbrev b : Expr := C (-165/8) (417/32)
private abbrev Aplus : Expr := a^2 + d
private abbrev Aminus : Expr := a^2 - d

def chartG : Expr := C (-1/3332) (-2/2499) *
  ((C 118 60 * Expr.s + C 156 (69/2)) * Expr.t - C 156 (69/2) * Expr.s + C 288 128)

def chartLf : Expr := 2 * b * d * (a * Expr.t - b)
def chartLg : Expr := 2 * b * d * (a * Expr.s + b)
def chartQf : Expr := a * Aplus * Expr.s * Expr.t + b * Aplus * Expr.s -
  b * Aminus * Expr.t + 4 * a^2 * d

def chartQg : Expr := -(a * Aplus * Expr.s * Expr.t) - b * Aminus * Expr.s +
  b * Aplus * Expr.t - 4 * a^2 * d

def chartM : Expr := Expr.f^2 +
  C (23335979380411305/9142573010269636) (-256685364214285/4571286505134818) * Expr.f +
  C (44649296511110307/111996519375803041) (-2886885451827729/447986077503212164) * Expr.s +
  C (3317607896141091533/7167777240051394624) (677690583653850567/1791944310012848656)

def chartL : Expr :=
  C (-287384773949078688806717371/430762914076126579926624016)
    (-81557625814705269604141077/215381457038063289963312008) +
  C (1256455567493584412665635/2197769969776156020033796)
    (214486582192171922617190/549442492444039005008449) * Expr.f +
  C (-4766844858863040/111996519375803041) (-3149175549566448/111996519375803041) * Expr.s +
  C (9191218419936655190467815/26922682129757911245414001)
    (47475418018975282967719917/215381457038063289963312008) * Expr.t +
  C (-86993/153664) (-4947/38416) * Expr.f^2 +
  C (171357/235298) (2519877/7529536) * Expr.f * Expr.s +
  C (-47892880950890591270656509/53845364259515822490828002)
    (-647265901015780366495244709/1723051656304506319706496064) * Expr.f * Expr.t

def formulaFirst : Expr := chartLf * Expr.f - chartQf
def formulaSecond : Expr := chartLg * chartG^2 - Expr.f * chartQg
def formulaThird : Expr := d^2 * Expr.f * chartG^2 + a * d * (Expr.f^2 + chartG^2) +
  Expr.f * (a * Expr.s * Expr.t + b * (Expr.s - Expr.t) + d)
def formulaWeight : Expr := chartM * chartG^4 + Expr.f^2 * chartL

set_option maxHeartbeats 0 in
theorem first_matches_formula (T S f : SourceField) :
    termEval T S f refCertFirstTarget = formulaFirst.eval T S f :=
  eval_eq_of_checkExpr _ _ (by decide +kernel) T S f

set_option maxHeartbeats 0 in
theorem second_matches_formula (T S f : SourceField) :
    termEval T S f refCertSecondTarget = formulaSecond.eval T S f :=
  eval_eq_of_checkExpr _ _ (by decide +kernel) T S f

set_option maxHeartbeats 0 in
theorem third_matches_formula (T S f : SourceField) :
    termEval T S f refCertThirdTarget = formulaThird.eval T S f :=
  eval_eq_of_checkExpr _ _ (by decide +kernel) T S f

set_option maxHeartbeats 0 in
theorem weight_matches_formula (T S f : SourceField) :
    termEval T S f refCertWeightTarget = formulaWeight.eval T S f :=
  eval_eq_of_checkExpr _ _ (by decide +kernel) T S f

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
