import Hobbs.R2.TMachine
import Hobbs.R2.TVerify00
import Hobbs.R2.TVerify01
import Hobbs.R2.TVerify02
import Hobbs.R2.TVerify03
import Hobbs.R2.TVerify04
import Hobbs.R2.TVerify05
import Hobbs.R2.TVerify06
import Hobbs.R2.TVerify07
import Hobbs.R2.TVerify08
import Hobbs.R2.TVerify09
namespace Hobbs.MiddleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem move000 : Allowed d00 2 0 0 :=
  step_ok shape000 checked000 [] (by decide +kernel)

theorem move001 : Allowed d00 2 0 1 :=
  step_ok shape001 checked001 [(4,⟨[2,0,1,3],[0,1,5,4,2,3]⟩)] (by decide +kernel)

theorem move002 : Allowed d00 2 1 1 :=
  step_ok shape002 checked002 [(2,⟨[0,1,2,3],[0,4,1,3,2,5]⟩)] (by decide +kernel)

theorem move003 : Allowed d00 2 1 2 :=
  step_ok shape003 checked003 [(3,⟨[0,1,2,3],[0,1,3,2,4,5]⟩),(4,⟨[1,0,3,2],[0,4,2,3,1,5]⟩),(5,⟨[1,0,2,3],[0,2,4,1,3,5]⟩),(4,⟨[1,0,2,3],[0,2,4,1,3,5]⟩),(5,⟨[0,1,2,3],[0,1,3,2,4,5]⟩),(4,⟨[0,1,2,3],[0,1,3,2,4,5]⟩),(4,⟨[0,1,3,2],[0,3,1,4,2,5]⟩)] (by decide +kernel)

theorem move004 : Allowed d01 2 0 0 :=
  step_ok shape004 checked004 [(2,⟨[2,3,0,1],[1,5,0,2,3,4]⟩)] (by decide +kernel)

theorem move005 : Allowed d01 2 0 1 :=
  step_ok shape005 checked005 [(4,⟨[1,2,3,0],[1,3,4,5,0,2]⟩),(3,⟨[2,0,1,3],[0,1,5,4,2,3]⟩),(3,⟨[2,1,0,3],[1,0,5,4,3,2]⟩),(4,⟨[0,2,3,1],[0,2,4,5,1,3]⟩)] (by decide +kernel)

theorem move006 : Allowed d02 4 0 0 :=
  step_ok shape006 checked006 [] (by decide +kernel)

theorem move007 : Allowed d02 4 0 1 :=
  step_ok shape007 checked007 [(7,⟨[2,0,3,4,1,5],[4,6,7,0,2,5,1,8,3]⟩)] (by decide +kernel)

theorem move008 : Allowed d02 4 0 2 :=
  step_ok shape008 checked008 [] (by decide +kernel)

theorem move009 : Allowed d02 4 0 4 :=
  step_ok shape009 checked009 [] (by decide +kernel)

theorem move010 : Allowed d02 4 1 1 :=
  step_ok shape010 checked010 [(6,⟨[4,5,0,1,2,3],[2,8,1,3,0,4,5,6,7]⟩)] (by decide +kernel)

theorem move011 : Allowed d02 4 1 2 :=
  step_ok shape011 checked011 [(7,⟨[3,1,2,0,5,4],[5,6,7,0,2,4,3,1,8]⟩),(8,⟨[3,1,2,0,5,4],[5,6,7,0,2,4,3,1,8]⟩)] (by decide +kernel)

theorem move012 : Allowed d02 4 1 4 :=
  step_ok shape012 checked012 [] (by decide +kernel)

theorem move013 : Allowed d02 4 2 2 :=
  step_ok shape013 checked013 [] (by decide +kernel)

theorem move014 : Allowed d02 4 2 3 :=
  step_ok shape014 checked014 [] (by decide +kernel)

theorem move015 : Allowed d02 4 2 4 :=
  step_ok shape015 checked015 [] (by decide +kernel)

theorem move016 : Allowed d02 4 4 4 :=
  step_ok shape016 checked016 [] (by decide +kernel)

theorem move017 : Allowed d02 4 4 5 :=
  step_ok shape017 checked017 [] (by decide +kernel)

theorem move018 : Allowed d03 4 0 0 :=
  step_ok shape018 checked018 [] (by decide +kernel)

theorem move019 : Allowed d03 4 0 1 :=
  step_ok shape019 checked019 [] (by decide +kernel)

theorem move020 : Allowed d03 4 0 5 :=
  step_ok shape020 checked020 [] (by decide +kernel)

theorem move021 : Allowed d03 4 1 1 :=
  step_ok shape021 checked021 [] (by decide +kernel)

theorem move022 : Allowed d03 4 1 2 :=
  step_ok shape022 checked022 [] (by decide +kernel)

theorem move023 : Allowed d03 4 1 4 :=
  step_ok shape023 checked023 [] (by decide +kernel)

theorem move024 : Allowed d04 4 0 0 :=
  step_ok shape024 checked024 [] (by decide +kernel)

theorem move025 : Allowed d04 4 0 1 :=
  step_ok shape025 checked025 [] (by decide +kernel)

theorem move026 : Allowed d04 4 0 2 :=
  step_ok shape026 checked026 [] (by decide +kernel)

theorem move027 : Allowed d04 4 0 3 :=
  step_ok shape027 checked027 [] (by decide +kernel)

theorem move028 : Allowed d04 4 0 4 :=
  step_ok shape028 checked028 [] (by decide +kernel)

theorem move029 : Allowed d04 4 0 5 :=
  step_ok shape029 checked029 [] (by decide +kernel)

theorem move030 : Allowed d04 4 2 2 :=
  step_ok shape030 checked030 [] (by decide +kernel)

theorem move031 : Allowed d04 4 2 3 :=
  step_ok shape031 checked031 [(9,⟨[0,1,3,5,2,4],[0,1,2,6,4,7,3,5,8]⟩)] (by decide +kernel)

theorem move032 : Allowed d04 4 2 4 :=
  step_ok shape032 checked032 [] (by decide +kernel)

theorem move033 : Allowed d04 4 3 3 :=
  step_ok shape033 checked033 [(7,⟨[4,1,5,0,2,3],[3,4,8,0,6,5,1,2,7]⟩)] (by decide +kernel)

theorem move034 : Allowed d04 4 3 4 :=
  step_ok shape034 checked034 [] (by decide +kernel)

theorem move035 : Allowed d04 4 4 4 :=
  step_ok shape035 checked035 [] (by decide +kernel)

theorem move036 : Allowed d04 4 4 5 :=
  step_ok shape036 checked036 [] (by decide +kernel)

theorem move037 : Allowed d05 4 0 0 :=
  step_ok shape037 checked037 [] (by decide +kernel)

theorem move038 : Allowed d05 4 0 1 :=
  step_ok shape038 checked038 [] (by decide +kernel)

theorem move039 : Allowed d05 4 0 3 :=
  step_ok shape039 checked039 [] (by decide +kernel)

theorem move040 : Allowed d05 4 0 5 :=
  step_ok shape040 checked040 [] (by decide +kernel)

theorem move041 : Allowed d05 4 3 3 :=
  step_ok shape041 checked041 [(8,⟨[4,1,5,0,2,3],[3,4,8,0,6,5,1,2,7]⟩)] (by decide +kernel)

theorem move042 : Allowed d05 4 3 4 :=
  step_ok shape042 checked042 [] (by decide +kernel)

theorem move043 : Allowed d06 6 0 0 :=
  step_ok shape043 checked043 [] (by decide +kernel)

theorem move044 : Allowed d06 6 0 1 :=
  step_ok shape044 checked044 [] (by decide +kernel)

theorem move045 : Allowed d06 6 0 2 :=
  step_ok shape045 checked045 [] (by decide +kernel)

theorem move046 : Allowed d06 6 0 4 :=
  step_ok shape046 checked046 [] (by decide +kernel)

theorem move047 : Allowed d06 6 0 5 :=
  step_ok shape047 checked047 [] (by decide +kernel)

theorem move048 : Allowed d06 6 0 7 :=
  step_ok shape048 checked048 [] (by decide +kernel)

theorem move049 : Allowed d06 6 2 2 :=
  step_ok shape049 checked049 [] (by decide +kernel)

theorem move050 : Allowed d06 6 2 3 :=
  step_ok shape050 checked050 [] (by decide +kernel)

theorem move051 : Allowed d06 6 2 4 :=
  step_ok shape051 checked051 [] (by decide +kernel)

theorem move052 : Allowed d06 6 2 5 :=
  step_ok shape052 checked052 [(10,⟨[0,1,6,2,3,7,5,4],[0,1,2,4,3,11,5,6,8,7,9,10]⟩)] (by decide +kernel)

theorem move053 : Allowed d06 6 2 6 :=
  step_ok shape053 checked053 [] (by decide +kernel)

theorem move054 : Allowed d06 6 4 4 :=
  step_ok shape054 checked054 [] (by decide +kernel)

theorem move055 : Allowed d07 6 0 0 :=
  step_ok shape055 checked055 [] (by decide +kernel)

theorem move056 : Allowed d07 6 0 1 :=
  step_ok shape056 checked056 [] (by decide +kernel)

theorem move057 : Allowed d07 6 0 3 :=
  step_ok shape057 checked057 [] (by decide +kernel)

theorem move058 : Allowed d07 6 0 4 :=
  step_ok shape058 checked058 [] (by decide +kernel)

theorem move059 : Allowed d07 6 0 5 :=
  step_ok shape059 checked059 [] (by decide +kernel)

theorem move060 : Allowed d07 6 0 6 :=
  step_ok shape060 checked060 [] (by decide +kernel)

theorem move061 : Allowed d07 6 0 7 :=
  step_ok shape061 checked061 [] (by decide +kernel)

theorem move062 : Allowed d07 6 0 8 :=
  step_ok shape062 checked062 [] (by decide +kernel)

theorem move063 : Allowed d07 6 1 1 :=
  step_ok shape063 checked063 [] (by decide +kernel)

theorem move064 : Allowed d07 6 1 2 :=
  step_ok shape064 checked064 [] (by decide +kernel)

theorem move065 : Allowed d07 6 1 3 :=
  step_ok shape065 checked065 [] (by decide +kernel)

theorem move066 : Allowed d07 6 1 4 :=
  step_ok shape066 checked066 [] (by decide +kernel)

theorem move067 : Allowed d07 6 1 7 :=
  step_ok shape067 checked067 [] (by decide +kernel)

theorem move068 : Allowed d07 6 3 3 :=
  step_ok shape068 checked068 [] (by decide +kernel)

theorem move069 : Allowed d07 6 3 4 :=
  step_ok shape069 checked069 [] (by decide +kernel)

theorem move070 : Allowed d07 6 3 6 :=
  step_ok shape070 checked070 [] (by decide +kernel)

theorem move071 : Allowed d07 6 3 7 :=
  step_ok shape071 checked071 [] (by decide +kernel)

theorem move072 : Allowed d07 6 3 8 :=
  step_ok shape072 checked072 [] (by decide +kernel)

theorem move073 : Allowed d07 6 4 4 :=
  step_ok shape073 checked073 [] (by decide +kernel)

theorem move074 : Allowed d07 6 4 7 :=
  step_ok shape074 checked074 [] (by decide +kernel)

theorem move075 : Allowed d07 6 4 8 :=
  step_ok shape075 checked075 [] (by decide +kernel)

theorem move076 : Allowed d07 6 7 7 :=
  step_ok shape076 checked076 [] (by decide +kernel)

theorem move077 : Allowed d08 6 0 0 :=
  step_ok shape077 checked077 [] (by decide +kernel)

theorem move078 : Allowed d08 6 0 1 :=
  step_ok shape078 checked078 [] (by decide +kernel)

theorem move079 : Allowed d08 6 0 3 :=
  step_ok shape079 checked079 [] (by decide +kernel)

theorem move080 : Allowed d08 6 0 4 :=
  step_ok shape080 checked080 [] (by decide +kernel)

theorem move081 : Allowed d08 6 0 5 :=
  step_ok shape081 checked081 [] (by decide +kernel)

theorem move082 : Allowed d08 6 0 6 :=
  step_ok shape082 checked082 [] (by decide +kernel)

theorem move083 : Allowed d08 6 0 7 :=
  step_ok shape083 checked083 [] (by decide +kernel)

theorem move084 : Allowed d08 6 0 8 :=
  step_ok shape084 checked084 [] (by decide +kernel)

theorem move085 : Allowed d08 6 1 1 :=
  step_ok shape085 checked085 [] (by decide +kernel)

theorem move086 : Allowed d08 6 1 2 :=
  step_ok shape086 checked086 [] (by decide +kernel)

theorem move087 : Allowed d08 6 1 3 :=
  step_ok shape087 checked087 [] (by decide +kernel)

theorem move088 : Allowed d08 6 1 4 :=
  step_ok shape088 checked088 [] (by decide +kernel)

theorem move089 : Allowed d08 6 1 7 :=
  step_ok shape089 checked089 [] (by decide +kernel)

theorem move090 : Allowed d08 6 3 3 :=
  step_ok shape090 checked090 [] (by decide +kernel)

theorem move091 : Allowed d08 6 3 4 :=
  step_ok shape091 checked091 [] (by decide +kernel)

theorem move092 : Allowed d08 6 3 6 :=
  step_ok shape092 checked092 [] (by decide +kernel)

theorem move093 : Allowed d08 6 3 7 :=
  step_ok shape093 checked093 [] (by decide +kernel)

theorem move094 : Allowed d08 6 3 8 :=
  step_ok shape094 checked094 [] (by decide +kernel)

theorem move095 : Allowed d08 6 4 4 :=
  step_ok shape095 checked095 [(10,⟨[2,0,4,3,1,5,6,7],[1,2,7,0,8,10,3,9,4,6,5,11]⟩)] (by decide +kernel)

theorem move096 : Allowed d08 6 4 7 :=
  step_ok shape096 checked096 [] (by decide +kernel)

theorem move097 : Allowed d08 6 4 8 :=
  step_ok shape097 checked097 [] (by decide +kernel)

theorem move098 : Allowed d08 6 7 7 :=
  step_ok shape098 checked098 [] (by decide +kernel)

theorem move099 : Allowed d09 6 0 0 :=
  step_ok shape099 checked099 [] (by decide +kernel)

theorem move100 : Allowed d09 6 0 1 :=
  step_ok shape100 checked100 [] (by decide +kernel)

theorem move101 : Allowed d09 6 0 3 :=
  step_ok shape101 checked101 [] (by decide +kernel)

theorem move102 : Allowed d09 6 0 5 :=
  step_ok shape102 checked102 [] (by decide +kernel)

theorem move103 : Allowed d09 6 3 3 :=
  step_ok shape103 checked103 [] (by decide +kernel)

theorem move104 : Allowed d09 6 3 4 :=
  step_ok shape104 checked104 [] (by decide +kernel)

theorem move105 : Allowed d09 6 3 5 :=
  step_ok shape105 checked105 [] (by decide +kernel)

theorem move106 : Allowed d09 6 3 7 :=
  step_ok shape106 checked106 [] (by decide +kernel)

theorem move107 : Allowed d10 8 0 0 :=
  step_ok shape107 checked107 [] (by decide +kernel)

theorem move108 : Allowed d10 8 0 1 :=
  step_ok shape108 checked108 [] (by decide +kernel)

theorem move109 : Allowed d10 8 0 2 :=
  step_ok shape109 checked109 [] (by decide +kernel)

theorem move110 : Allowed d10 8 0 3 :=
  step_ok shape110 checked110 [] (by decide +kernel)

theorem move111 : Allowed d10 8 0 4 :=
  step_ok shape111 checked111 [] (by decide +kernel)

theorem move112 : Allowed d10 8 0 5 :=
  step_ok shape112 checked112 [] (by decide +kernel)

theorem move113 : Allowed d10 8 0 6 :=
  step_ok shape113 checked113 [] (by decide +kernel)

theorem move114 : Allowed d10 8 0 7 :=
  step_ok shape114 checked114 [] (by decide +kernel)

theorem move115 : Allowed d10 8 0 8 :=
  step_ok shape115 checked115 [] (by decide +kernel)

theorem move116 : Allowed d10 8 0 9 :=
  step_ok shape116 checked116 [] (by decide +kernel)

theorem move117 : Allowed d10 8 0 10 :=
  step_ok shape117 checked117 [] (by decide +kernel)

theorem move118 : Allowed d10 8 2 2 :=
  step_ok shape118 checked118 [] (by decide +kernel)

theorem move119 : Allowed d10 8 2 3 :=
  step_ok shape119 checked119 [] (by decide +kernel)

theorem move120 : Allowed d10 8 2 4 :=
  step_ok shape120 checked120 [] (by decide +kernel)

theorem move121 : Allowed d10 8 2 5 :=
  step_ok shape121 checked121 [] (by decide +kernel)

theorem move122 : Allowed d10 8 2 6 :=
  step_ok shape122 checked122 [] (by decide +kernel)

theorem move123 : Allowed d10 8 2 7 :=
  step_ok shape123 checked123 [] (by decide +kernel)

theorem move124 : Allowed d10 8 2 8 :=
  step_ok shape124 checked124 [] (by decide +kernel)

theorem move125 : Allowed d10 8 2 9 :=
  step_ok shape125 checked125 [] (by decide +kernel)

theorem move126 : Allowed d10 8 3 3 :=
  step_ok shape126 checked126 [] (by decide +kernel)

theorem move127 : Allowed d10 8 3 4 :=
  step_ok shape127 checked127 [] (by decide +kernel)

theorem move128 : Allowed d10 8 3 5 :=
  step_ok shape128 checked128 [] (by decide +kernel)

theorem move129 : Allowed d10 8 3 6 :=
  step_ok shape129 checked129 [] (by decide +kernel)

theorem move130 : Allowed d10 8 3 7 :=
  step_ok shape130 checked130 [] (by decide +kernel)

theorem move131 : Allowed d10 8 3 8 :=
  step_ok shape131 checked131 [] (by decide +kernel)

theorem move132 : Allowed d10 8 4 4 :=
  step_ok shape132 checked132 [] (by decide +kernel)

theorem move133 : Allowed d10 8 4 5 :=
  step_ok shape133 checked133 [] (by decide +kernel)

theorem move134 : Allowed d10 8 4 6 :=
  step_ok shape134 checked134 [] (by decide +kernel)

theorem move135 : Allowed d10 8 4 7 :=
  step_ok shape135 checked135 [] (by decide +kernel)

theorem move136 : Allowed d10 8 5 5 :=
  step_ok shape136 checked136 [(11,⟨[0,2,1,8,9,3,4,5,6,7],[2,0,1,5,4,3,6,14,7,8,9,10,11,12,13]⟩)] (by decide +kernel)

theorem move137 : Allowed d10 8 5 6 :=
  step_ok shape137 checked137 [] (by decide +kernel)

theorem move138 : Allowed d10 8 6 6 :=
  step_ok shape138 checked138 [] (by decide +kernel)

theorem move139 : Allowed d11 10 0 0 :=
  step_ok shape139 checked139 [] (by decide +kernel)

theorem move140 : Allowed d11 10 0 1 :=
  step_ok shape140 checked140 [] (by decide +kernel)

theorem move141 : Allowed d11 10 0 3 :=
  step_ok shape141 checked141 [] (by decide +kernel)

theorem move142 : Allowed d11 10 0 4 :=
  step_ok shape142 checked142 [] (by decide +kernel)

theorem move143 : Allowed d11 10 0 5 :=
  step_ok shape143 checked143 [] (by decide +kernel)

theorem move144 : Allowed d11 10 0 6 :=
  step_ok shape144 checked144 [] (by decide +kernel)

theorem move145 : Allowed d11 10 0 8 :=
  step_ok shape145 checked145 [] (by decide +kernel)

theorem move146 : Allowed d11 10 0 9 :=
  step_ok shape146 checked146 [] (by decide +kernel)

theorem move147 : Allowed d11 10 0 10 :=
  step_ok shape147 checked147 [] (by decide +kernel)

theorem move148 : Allowed d11 10 0 12 :=
  step_ok shape148 checked148 [] (by decide +kernel)

theorem move149 : Allowed d11 10 0 13 :=
  step_ok shape149 checked149 [] (by decide +kernel)

theorem move150 : Allowed d11 10 1 1 :=
  step_ok shape150 checked150 [] (by decide +kernel)

theorem move151 : Allowed d11 10 1 2 :=
  step_ok shape151 checked151 [] (by decide +kernel)

theorem move152 : Allowed d11 10 1 4 :=
  step_ok shape152 checked152 [] (by decide +kernel)

theorem move153 : Allowed d11 10 1 6 :=
  step_ok shape153 checked153 [] (by decide +kernel)

theorem move154 : Allowed d11 10 1 10 :=
  step_ok shape154 checked154 [] (by decide +kernel)

theorem move155 : Allowed d11 10 4 4 :=
  step_ok shape155 checked155 [] (by decide +kernel)

theorem move156 : Allowed d11 10 4 9 :=
  step_ok shape156 checked156 [] (by decide +kernel)

end Hobbs.MiddleGraph
