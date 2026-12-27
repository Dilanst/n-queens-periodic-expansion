import ReinasAnaliticas.Base

/-!
Se conserva el orden de las 49 filas firmadas. Cada par lleva el centro
y el radio decimal impresos, en unidades de 10⁻²⁴. Se añade una guarda de 10⁻⁹ por fila.
La prueba no presupone el TOTAL impreso. Las dos integrales proceden de TERCIOS.csv.
El perfil de ambas fuentes es candidato_M16d14.json, SHA-256
25d0bae0401917dc8c165890557ac9c05fd13754e89b2df720b54f06ceb36816.
Las hipótesis físicas son la validez de cada recinto, la suma exhaustiva que define B
y la identificación de las integrales con las de la fórmula del artículo.
-/

namespace ReinasAnaliticas.Recintos

def escala : ℤ := 1000000000000000000000000
def guarda : ℤ := 1000000000000000

def filas : List (ℤ × ℤ) := [
  /- T1_raices -/ (208325313307200000000000, 815490655691000000000),
  /- T1_una_cubo -/ (-225067119311900000000000, 3819267913863000000000),
  /- T1_una_R -/ (-219344707901600000000000, 378715304531000000000),
  /- T1_una_directa -/ (-1806275499787000000000000, 3211467068896000000000),
  /- T1_una_A -/ (-79024921429160000000000, 981678794440500000000),
  /- T1_una_igual -/ (505127592344900000000000, 215392481687900000000),
  /- T1_una_doble -/ (-482298951682100000000000, 599493412025800000000),
  /- T1_dist_vol -/ (103060213354100000000000, 174208196967800000000),
  /- T1_dist_simple -/ (-472740979496500000000000, 375239860036900000000),
  /- T1_dist_doble -/ (217006352288400000000000, 20513753936320000000),
  /- T1_centro_O_vol -/ (77257245917250000000000, 182813836340300000000),
  /- T1_centro_O_igual -/ (-707847265639500000000000, 1191827246216000000000),
  /- T1_centro_C_vol_D -/ (-1099519099782000000000000, 3612724305406000000000),
  /- T1_centro_C_vol_A -/ (-316340413081600000000000, 2549407936171000000000),
  /- T1_centro_C_R -/ (-277930250188900000000000, 651897236048900000000),
  /- T1_centro_C_C -/ (-277930250188900000000000, 609072033368600000000),
  /- T1_centro_C_A -/ (-1791112242373000000000000, 6437186508528000000000),
  /- T1_centro_C_igual -/ (-1420847334277000000000000, 2031623929756000000000),
  /- T1_centro_C_doble_D -/ (333942910446100000000000, 1438697582613000000000),
  /- T1_centro_C_doble_A -/ (-1229836556236000000000000, 3537740826214000000000),
  /- T1_centro_C_doble_D_A -/ (619733259479400000000000, 1308411829530000000000),
  /- T1_centro_C_doble_A_R -/ (-153831867442700000000000, 72098112897500000000),
  /- T1_centro_C_doble_A_C -/ (-463129774459300000000000, 451214269312700000000),
  /- T1_centro_C_doble_A_igual -/ (344705499677200000000000, 40849826605510000000),
  /- resto_P_C -/ (-2406386759382000000000000, 2489031041541000000000),
  /- resto_P_DA -/ (584065571891600000000000, 5205523406870000000000),
  /- resto_P_DA_dd -/ (651883739190900000000000, 1015651396342000000000),
  /- resto_K_C -/ (0, 3000368524362000),
  /- resto_K_D -/ (0, 3000367266775000),
  /- resto_J0J1 -/ (145785521239400000000000, 269682768249600000000),
  /- resto_T2_id -/ (-421450601677000000000000, 334436731963300000000),
  /- resto_T2_C -/ (-848174159029000000000000, 4563916627663000000000),
  /- resto_T2_C_d0 -/ (552161844792500000000000, 2536511930417000000000),
  /- resto_T2_C_d1 -/ (552161844792500000000000, 2536511532232000000000),
  /- resto_T2_C_dd -/ (-1470577138529000000000000, 676816210968500000000),
  /- resto_T2_D1_d -/ (-58662239502770000000000, 1492323951800000000000),
  /- resto_T2_D1 -/ (1888114565538000000000000, 6154082361462000000000),
  /- resto_T2_D2 -/ (7286967427155000000000000, 18478132467320000000000),
  /- resto_T2_D2_DD_dd -/ (292444585015300000000000, 2315207176834000000000),
  /- resto_T2_D2_DA_dd -/ (2952350828069000000000000, 4170765650652000000000),
  /- resto_T3_O -/ (-4736901535759000000000000, 21355684839390000000000),
  /- resto_T3_O_dd -/ (-1175670003092000000000000, 1475512467447000000000),
  /- resto_T3_C -/ (-36683280632260000000000, 3608839235648000000000),
  /- resto_T3_C_d -/ (3449862114265000000000000, 2432519676472000000000),
  /- resto_T3_repetida -/ (-1010255184690000000000000, 329763280262800000000),
  /- src_K -/ (1735327594637000000000000, 582049269713900000000),
  /- src_regular -/ (-99261284942600000000000, 5998874687208000000000),
  /- src_bordes -/ (-49110148436260000000000, 758845196748000000000),
  /- src_centro -/ (-310316203412600000000000, 822978603527900000000)]

def inferior (p : ℤ × ℤ) : ℤ := p.1 - (p.2 + guarda)
def superior (p : ℤ × ℤ) : ℤ := p.1 + (p.2 + guarda)

/-- Intervalo cerrado para cada valor físico, en el mismo orden y sin filas omitidas. -/
def EnCajas : List (ℤ × ℤ) → List ℝ → Prop
  | [], [] => True
  | p :: ps, x :: xs =>
    (inferior p : ℝ) ≤ (escala : ℝ) * x ∧ (escala : ℝ) * x ≤ (superior p : ℝ) ∧ EnCajas ps xs
  | _, _ => False

def Cubiertas (xs : List ℝ) : Prop := EnCajas filas xs

/-- Desigualdades enteras que equivalen al redondeo hacia fuera a seis decimales. -/
def SumasVerificadas : Prop :=
  filas.length = 49 ∧ 1000000000 * guarda = escala ∧
  -1270553 * escala ≤ 1000000 * (filas.map inferior).sum ∧
  1000000 * (filas.map superior).sum ≤ -1021931 * escala

def Integrales (JR JD : ℝ) : Prop :=
  4161823714018861/10000000000000000 ≤ JR ∧ JR ≤ 4161823714019178/10000000000000000 ∧
  6698890520875675/10000000000000000 ≤ JD ∧ JD ≤ 6698890520876184/10000000000000000

def RangoB (B : ℝ) : Prop :=
  -(1270553:ℝ)/1000000 ≤ B ∧ B ≤ -(1021931:ℝ)/1000000

def Rangob3 (b : ℝ) : Prop := 2003/1000 < b ∧ b < 20031/10000

def Objetivo : Prop :=
  ∀ {xs : List ℝ} {B b JR JD : ℝ}, Cubiertas xs → B = xs.sum →
  Integrales JR JD → b = (8*JR + 4*JD)/3 →
  (B < -(101:ℝ)/100 ∧ 2 < b ∧ b < 501/250) ∧ 407/10000 < -2*B-b

/-- Sólo las implicaciones aritméticas del último paso del cálculo del perfil.
La cota inicial del residuo y las constantes analíticas siguen siendo externas. -/
def PasoPerfil : Prop :=
  ∀ ρ : ℝ, ρ ≤ 85/10^21 →
  let r : ℝ := 43/10^17
  5000*40*r < 1 ∧ 5000*(ρ+20*r*r) < r ∧ 5*r/(1-r) < 3/10^15 ∧ r/(1-r) < 5/10^16

end ReinasAnaliticas.Recintos
